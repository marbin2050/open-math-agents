"""Complete finite census of the exceptional squarefree cores for A287616.

Python standard library only. Binary sumsets use exact integer bitsets;
every candidate left by the bounded third-coordinate window gets a complete
search. Independent direct triple enumeration and all negative checks run
before an output file is written. No asymptotic cutoff is assumed.
"""

import argparse
import hashlib
import json
import math
from pathlib import Path
import sys
from time import perf_counter


UNITS30 = (1, 7, 11, 13, 17, 19, 23, 29)


def primes_to(n):
    flags = bytearray(b"\1") * (n + 1)
    flags[:2] = b"\0\0"
    for p in range(2, math.isqrt(n) + 1):
        if flags[p]:
            flags[p*p::p] = b"\0" * ((n-p*p)//p + 1)
    return [p for p in range(2, n+1) if flags[p]]


def squarefree(m, primes):
    for p in primes:
        if p*p > m:
            return True
        if m % (p*p) == 0:
            return False
    return True


def bits_to_indices(bits):
    for byte_index, byte in enumerate(bits.to_bytes((bits.bit_length()+7)//8, "little")):
        while byte:
            low = byte & -byte
            yield 8*byte_index + low.bit_length()-1
            byte -= low


def binary_masks(jmax):
    raw = bytearray((jmax+8)//8)
    i = t = 0
    while t <= jmax:
        raw[t >> 3] |= 1 << (t & 7)
        i += 1
        t += i
    triangular = int.from_bytes(raw, "little")
    cap = (1 << (jmax+1))-1
    result = {}
    for v0 in (1, 5):
        bits = 0
        for v in range(v0, math.isqrt(24*jmax+1)+1, 6):
            shift = (v*v-1)//24
            bits |= (triangular << shift) & cap
        result[v0] = bits
    return result


def has_full_representation(m, s, binary_bytes, after=0):
    alpha = 23*s*s % 120
    j = (m-alpha)//120
    w0 = s % 10
    first = w0 if after < w0 else w0 + 10*((after-w0)//10+1)
    data = binary_bytes[s % 6]
    for w in range(first, math.isqrt(m//3)+1, 10):
        index = j-(20+3*w*w-alpha)//120
        if index < 0:
            break
        if data[index >> 3] & (1 << (index & 7)):
            return True
    return False


def independent_has_representation(m, s):
    """No sumset bitsets: enumerate w,v and test the remaining square."""
    v0, w0 = s % 6, s % 10
    budget = m-15-5*v0*v0
    if budget < 0:
        return False
    for w in range(w0, math.isqrt(budget//3)+1, 10):
        vmax = math.isqrt((m-15-3*w*w)//5)
        for v in range(v0, vmax+1, 6):
            remainder = m-5*v*v-3*w*w
            if remainder % 15:
                continue
            u2 = remainder//15
            u = math.isqrt(u2)
            if u > 0 and u % 2 and u*u == u2:
                return True
    return False


def independent_small_check(limit, bad):
    """Enumerate all positive triples, then test every admissible core/coset."""
    represented = set()
    coset = {(s % 6, s % 10): s for s in UNITS30}
    for u in range(1, math.isqrt(limit//15)+1, 2):
        for v in range(1, math.isqrt(max(0, (limit-15*u*u)//5))+1, 2):
            if v % 3 == 0:
                continue
            left = limit-15*u*u-5*v*v
            for w in range(1, math.isqrt(left//3)+1, 2):
                if w % 5 == 0:
                    continue
                m = 15*u*u+5*v*v+3*w*w
                represented.add((m, coset[v % 6, w % 10]))
    checks = 0
    for m in range(1, limit+1):
        if m % 120 not in (23, 47):
            continue
        # Deliberately checks all possible square divisors, not the prime sieve.
        if any(m % (d*d) == 0 for d in range(2, math.isqrt(m)+1)):
            continue
        for s in UNITS30:
            if m % 120 != 23*s*s % 120:
                continue
            if ((m, s) in bad) == ((m, s) in represented):
                raise ArithmeticError(("independent small-census mismatch", m, s))
            checks += 1
    return checks


def decimal_grid(numerator, denominator, digits, upward=False):
    q, remainder = divmod(numerator*10**digits, denominator)
    q += bool(upward and remainder)
    return f"{q//10**digits}.{q%10**digits:0{digits}d}"


def census(limit):
    start = perf_counter()
    jmax = (limit-23)//120
    masks = binary_masks(jmax)
    binary_bytes = {v: bits.to_bytes((jmax+8)//8, "little") for v, bits in masks.items()}
    primes = primes_to(math.isqrt(limit))
    bad = set()
    stats = []
    print(f"Binary sumsets complete: {perf_counter()-start:.3f}s", file=sys.stderr, flush=True)
    for s in UNITS30:
        alpha = 23*s*s % 120
        last = (limit-alpha)//120
        cap = (1 << (last+1))-1
        bits = 0
        next_w = s % 10
        max_w = math.isqrt(limit//3)
        window = min(160, max_w)
        while True:
            while next_w <= window:
                shift = (20+3*next_w*next_w-alpha)//120
                if shift > last:
                    break
                bits |= (masks[s % 6] << shift) & cap
                next_w += 10
            missing = cap ^ bits
            if missing.bit_count() <= 5000 or window == max_w or next_w > max_w:
                break
            window = min(2*window, max_w)
        candidates = fallback_hits = bad_count = 0
        for j in bits_to_indices(missing):
            m = 120*j+alpha
            if not squarefree(m, primes):
                continue
            candidates += 1
            if has_full_representation(m, s, binary_bytes, after=window):
                fallback_hits += 1
            else:
                bad.add((m, s))
                bad_count += 1
        stats.append(dict(inverse_coset_mod30=s, last_window=window,
                          initial_missing=missing.bit_count(),
                          squarefree_candidates=candidates,
                          fallback_hits=fallback_hits, bad_core_cosets=bad_count))
        print(f"s={s}: missing {missing.bit_count()}, squarefree {candidates}, "
              f"fallback hits {fallback_hits}, bad {bad_count}", file=sys.stderr, flush=True)
    small_limit = min(limit, 1000000)
    small_checks = independent_small_check(small_limit, bad)
    for m, s in sorted(bad):
        if independent_has_representation(m, s):
            raise ArithmeticError(("independent negative check failed", m, s))
        if any(m % (d*d) == 0 for d in range(2, math.isqrt(m)+1)):
            raise ArithmeticError(("independent squarefree check failed", m, s))
    rows = []
    for m in sorted({m for m, _ in bad}):
        bad_s = sorted(s for mm, s in bad if mm == m)
        r_classes = sorted(pow(s, -1, 30)+30*t for s in bad_s for t in range(4))
        if any(math.gcd(r, 120) != 1 or m*r*r % 120 != 23 for r in r_classes):
            raise ArithmeticError(("prime-class reconstruction failed", m, bad_s, r_classes))
        rows.append(dict(m=m, bad_inverse_cosets_mod30=bad_s,
                         prime_classes_mod120=r_classes))
    scale = 10**30
    lower = sum(len(row['bad_inverse_cosets_mod30'])*math.isqrt(120*scale*scale//row['m'])
                for row in rows)
    upper = lower+len(bad)
    denominator = 4*scale
    data = dict(limit=limit, admissible_core_residues_mod120=[23, 47],
                number_distinct_cores=len(rows), number_core_cosets=len(bad),
                number_pairs_mod120=4*len(bad),
                max_bad_core=max((row['m'] for row in rows), default=None),
                small_check_limit=small_limit, small_core_coset_checks=small_checks,
                independent_negative_checks=len(bad), coset_statistics=stats,
                kappa_partial_sum=dict(
                    exact_formula='sqrt(120)/4 * sum(len(bad_inverse_cosets_mod30)/sqrt(m))',
                    lower_numerator=str(lower), upper_numerator=str(upper),
                    denominator=str(denominator),
                    decimal_lower=decimal_grid(lower, denominator, 12),
                    decimal_upper=decimal_grid(upper, denominator, 12, upward=True)),
                rows=rows)
    print(f"All checks passed in {perf_counter()-start:.3f}s", file=sys.stderr, flush=True)
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=10**9)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.limit < 47:
        parser.error('--limit must be at least 47')
    data = census(args.limit)
    payload = (json.dumps(data, indent=2, ensure_ascii=True)+"\n").encode('utf-8')
    if args.output:
        args.output.write_bytes(payload)
        print(f"Output SHA256 {hashlib.sha256(payload).hexdigest()}", file=sys.stderr)
    else:
        print(payload.decode('utf-8'), end='')


if __name__ == '__main__':
    main()
