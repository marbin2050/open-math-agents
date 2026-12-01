#!/usr/bin/env python3
"""Finite bit-overlap certificates for Sun's A002893 Wieferich cases.

Python 3.8+, standard library only. Default exponent range: 1<=e<=2**32.
At e>=2 certify p**(e-1) & ((p-1)*p**(e-1)) != 0. No huge power or
polynomial is constructed for the large range. e=1 is checked modulo a
small prime, using the degree-one reduction credited to @k-irona.
"""

import argparse
import json
from math import isqrt
import os
import time

CASES = {1093: 83, 3511: 103}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def v2(n):
    require(n > 0, 'v2 requires a positive integer.')
    return (n & -n).bit_length() - 1


def prime_small(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def jumps(p, depth, bits):
    c = v2(p - 1) + v2(p + 1) - 1
    require(bits > depth + c, 'Not enough bits for every prefix guard.')
    mask = (1 << bits) - 1
    result = [p & mask]
    for j in range(1, depth + 1):
        result.append(result[-1] * result[-1] & mask)
        require(result[j] == pow(p, 1 << j, 1 << bits), 'Power-jump mismatch.')
        require(result[j] % (1 << (j + c)) == 1, 'Invalid whole-prefix congruence.')
        require(result[j] % (1 << (j + c + 1)) != 1, 'Incorrect v2 shift constant.')
    return c, mask, result


def e_one_certificate(p, q):
    """H_p(X)=X**p G_p(1/X) is monic; enumerate every residue modulo q."""
    require(prime_small(p) and prime_small(q), 'Nonprime base or test modulus.')
    require(pow(2, p - 1, p * p) == 1, 'Base is not a base-2 Wieferich prime.')
    choose = central = 1
    coeff = []
    for k in range(p + 1):
        coeff.append((choose * choose * central) % q)
        if k != p:
            choose = choose * (p - k) // (k + 1)
            central = central * 2 * (2 * k + 1) // (k + 1)
    require(coeff[0] == 1, 'Reciprocal is not monic.')
    roots = []
    for z in range(q):
        # coeff is descending for H_p, because it is ascending for G_p.
        value = 0
        for a in coeff:
            value = (value * z + a) % q
        if value == 0:
            roots.append(z)
    require(not roots, 'Unresolved e=1 modular root: {}'.format(roots))
    return dict(modulus=q, roots=0, reciprocal_leading=coeff[0], reciprocal_constant=coeff[-1])


def self_check(p, bits):
    """Compare prefix survivors with independent pow(), then literal small powers."""
    depth = 12
    c, mask, power = jumps(p, depth, bits)
    states = [(0, 1), (1, p & mask)]
    for j in range(1, depth + 1):
        low = (1 << (j + c)) - 1
        states = [(i, x) for i, x in states if not (x & ((p - 1) * x) & low)]
        reference = []
        for i in range(1 << j):
            x = pow(p, i, 1 << bits)
            if not (x & ((p - 1) * x) & low):
                reference.append((i, x))
        require(sorted(states) == reference, 'False prefix pruning at depth {}'.format(j))
        states = [(i, x) for i, x in states] + [
            (i + (1 << j), x * power[j] & mask) for i, x in states]
    x = p
    for i in range(1, 4096):
        require(x & ((p - 1) * x) != 0, 'Literal small-power overlap failed.')
        require(x & mask == pow(p, i, 1 << bits), 'Literal/modular power mismatch.')
        x *= p


def certify(p, depth, bits):
    c, mask, power = jumps(p, depth, bits)
    low_masks = [(1 << (j + c)) - 1 for j in range(depth + 1)]
    visited = [0] * (depth + 1)
    kept = [0] * (depth + 1)
    tail_bits = [0] * bits
    tail_rejected = zero_leaves = 0
    stack = [(1, 1, p & mask), (1, 0, 1)]
    peak_stack = len(stack)
    start = time.perf_counter()
    while stack:
        j, i, x = stack.pop()
        visited[j] += 1
        overlap = x & ((p - 1) * x)
        if overlap & low_masks[j]:
            continue
        kept[j] += 1
        if j == depth:
            if i == 0:
                zero_leaves += 1
            else:
                require(overlap != 0, 'Unresolved exponent e={} at p={}; increase --bits.'.format(i + 1, p))
                bit = (overlap & -overlap).bit_length() - 1
                require(bit < bits, 'Invalid leaf witness bit.')
                tail_bits[bit] += 1
                tail_rejected += 1
            continue
        stack.append((j + 1, i + (1 << j), x * power[j] & mask))
        stack.append((j + 1, i, x))
        peak_stack = max(peak_stack, len(stack))
    pruned = [visited[j] - kept[j] for j in range(depth + 1)]
    require(visited[1] == 2, 'Initial partition failed.')
    require(all(visited[j] == 2 * kept[j - 1] for j in range(2, depth + 1)), 'Child partition failed.')
    weighted = sum(pruned[j] * (1 << (depth - j)) for j in range(1, depth + 1))
    require(zero_leaves == 1 and tail_rejected + zero_leaves == kept[depth], 'Leaf partition failed.')
    require(weighted + tail_rejected + zero_leaves == 1 << depth, 'Coverage is incomplete.')
    require(peak_stack <= depth + 1, 'DFS stack exceeded its deterministic bound.')
    return dict(p=p, depth=depth, bits=bits, C=c, visited=sum(visited),
                visited_by_depth=visited[1:], kept_by_depth=kept[1:],
                prefix_pruned_by_depth=pruned[1:], prefix_covered=weighted,
                tail_rejected=tail_rejected, tail_witness_bit_counts={
                    str(bit): count for bit, count in enumerate(tail_bits) if count},
                zero_leaves=zero_leaves, nonzero_exponents_certified=(1 << depth) - 1,
                peak_stack=peak_stack, seconds=round(time.perf_counter() - start, 3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--depth', type=int, default=32)
    parser.add_argument('--bits', type=int, default=256)
    parser.add_argument('--primes', type=int, nargs='+', choices=sorted(CASES), default=sorted(CASES))
    args = parser.parse_args()
    require(1 <= args.depth <= 40 and args.bits >= 64, 'Supported depths are 1..40, bits>=64.')
    start = time.perf_counter()
    print('PID={}; range 1<=e<=2**{}; bits={}'.format(os.getpid(), args.depth, args.bits), flush=True)
    for p in sorted(set(args.primes)):
        modular = e_one_certificate(p, CASES[p])
        self_check(p, args.bits)
        print('SELF_CHECK_PASS p={}; e1={}'.format(p, json.dumps(modular, sort_keys=True)), flush=True)
        result = certify(p, args.depth, args.bits)
        print(json.dumps(result, sort_keys=True), flush=True)
    print('SUCCESS: every requested exponent is covered; total seconds={:.3f}.'.format(time.perf_counter() - start), flush=True)
    print('The irreducibility application uses the stated factor-degree reduction; this Python certificate is not a Lean proof.')


if __name__ == '__main__':
    main()
