#!/usr/bin/env python3
"""Exact interval certificate for simultaneous binary palindromes x and x**m.

Python 3.8+, standard library only.  The companion Markdown proves the two
analytic cylinder exclusions used at width 9.  All frontier arithmetic is integer.
Run: python BinaryPalindromeHigherPowers.py
"""

import argparse
import time

EXPONENTS = tuple(range(4, 16))


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def reverse_bits(n, width):
    """The input is a residue 0<=n<2**width; retain the full zero padding."""
    return int(format(n, '0{}b'.format(width))[::-1], 2)


def compatible_mask(r, width, m, old_mask):
    v = reverse_bits(r, width)
    u = reverse_bits(pow(r, m, 1 << width), width)
    left = v ** m
    right = (v + 1) ** m
    shift = (width - 1) * (m - 1)
    kept = 0
    # Each q is inherited unchanged from the previous width.
    for q in range(m):
        if old_mask & (1 << q):
            s = shift + q
            if left < ((u + 1) << s) and (u << s) < right:
                kept |= 1 << q
    return kept


def certify(m, max_width):
    require(4 <= m <= 15, 'The written cylinder bounds here require 4<=m<=15.')
    frontier = {1: (1 << m) - 1}  # At width 1 every q=0,...,m-1 is possible.
    peak_residues, peak_pairs = 1, m
    tested = removed_plus = removed_minus = 0
    start = time.perf_counter()
    for width in range(2, max_width + 1):
        following = {}
        high_bit = 1 << (width - 1)
        for r, qmask in frontier.items():
            for child in (r, r + high_bit):
                # These remove entire cylinders, not just individual integers.
                # The +1 cylinder argument assumes x>1, leaving the known x=1.
                if width == 9 and child == 1:
                    removed_plus += bin(qmask).count('1')
                    continue
                # The -1 cylinder is pruned ONLY for odd m.
                if width == 9 and m % 2 == 1 and child == 511:
                    removed_minus += bin(qmask).count('1')
                    continue
                tested += bin(qmask).count('1')
                mask = compatible_mask(child, width, m, qmask)
                if mask:
                    following[child] = mask
        frontier = following
        peak_residues = max(peak_residues, len(frontier))
        peak_pairs = max(peak_pairs, sum(bin(mask).count('1') for mask in frontier.values()))
        if not frontier:
            return dict(m=m, empty_width=width, peak_residues=peak_residues,
                        peak_pairs=peak_pairs, tested_pairs=tested,
                        plus_pairs_removed=removed_plus, minus_pairs_removed=removed_minus,
                        seconds=round(time.perf_counter() - start, 3))
    raise RuntimeError('Unresolved frontier for m={} at width {}: {} residues, {} pairs'.format(
        m, max_width, len(frontier), sum(bin(mask).count('1') for mask in frontier.values())))


def literal_self_check(exponents, limit):
    for width in range(1, 10):
        for n in range(1 << width):
            alternate = sum(((n >> j) & 1) << (width - 1 - j) for j in range(width))
            require(reverse_bits(n, width) == alternate, 'Bit-reversal self-check failed.')
    roots = []
    for x in range(1, limit + 1):
        bits = bin(x)[2:]
        if bits == bits[::-1]:
            roots.append(x)
    for m in exponents:
        hits = [x for x in roots if bin(x ** m)[2:] == bin(x ** m)[2:][::-1]]
        require(hits == [1], 'Literal counterexample or missing unit for m={}: {}'.format(m, hits))
    return len(roots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exponents', type=int, nargs='+', default=list(EXPONENTS))
    parser.add_argument('--max-width', type=int, default=7000)
    parser.add_argument('--literal-limit', type=int, default=65535)
    args = parser.parse_args()
    require(args.max_width >= 9, 'The maximum width must be at least 9.')
    require(args.literal_limit >= 1, 'The literal self-check must include x=1.')
    exponents = sorted(set(args.exponents))
    require(bool(exponents), 'No exponents selected.')
    start = time.perf_counter()
    count = literal_self_check(exponents, args.literal_limit)
    print('Literal self-check: {} palindromic roots among 1<=x<={}; only x=1 for each selected m.'.format(
        count, args.literal_limit), flush=True)
    keys = ('m', 'empty_width', 'peak_residues', 'peak_pairs', 'tested_pairs',
            'plus_pairs_removed', 'minus_pairs_removed', 'seconds')
    print(','.join(keys), flush=True)
    for m in exponents:
        result = certify(m, args.max_width)
        print(','.join(str(result[k]) for k in keys), flush=True)
    print('All selected frontiers are empty. Total seconds: {:.3f}'.format(time.perf_counter() - start))
    print('Complete classifications use the digit-window lemma and cylinder proofs in the companion note.')
    print('These Python computations are not claimed as Lean-verified proofs.')


if __name__ == '__main__':
    main()
