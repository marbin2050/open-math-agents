#!/usr/bin/env python3
"""Exact finite verification of OEIS A367857 (standard library only).

For n >= 4, put B = binomial(n, floor(n/2)) + 1.  The symmetric
binomial coefficients are digits in base B, so B is a witness.

Completeness uses the elementary mirror-carry argument recorded in project
note #645557: if (b+1)**n < b**(n+1), palindromicity forces every carry in
the symmetric binomial expansion to vanish.  Thus b >= B in that case.
For each n checked here we certify (n+1)**n < n**(n+1) using integers.
For b >= n, monotonicity of (1+1/b)**n gives no overflow as well.
Consequently every smaller possible witness is among 2 <= b < n.

For each base, powers are advanced by multiplication.  No-overflow pairs
are discarded exactly; otherwise compare the exact first and last digits,
then run a full palindrome test on survivors.  No logarithms or floats
enter any mathematical comparison.  A second literal search checks the
full minima up to --independent-max-n without using the carry argument.

This is an ordinary Python computation, not a Lean certificate.
Example: python PalindromeBaseSearch.py --max-n 2000
"""

import argparse
import hashlib
import json
import math
import time


def palindrome(value, base, top):
    """Compare all mirrored digit pairs; top is the highest base power."""
    while top >= base:
        first, middle = divmod(value, top)
        middle, last = divmod(middle, base)
        if first != last:
            return False
        value = middle  # Inner leading zeroes remain significant through top.
        top //= base * base
    return True


def literal_palindrome(value, base):
    digits = []
    while value:
        value, digit = divmod(value, base)
        digits.append(digit)
    return digits == digits[::-1]


def verify(max_n, independent_max_n):
    started = time.perf_counter()
    minima = {}
    for n in range(4, max_n + 1):
        coefficients = [1]
        for j in range(n):
            coefficient, remainder = divmod(coefficients[-1] * (n - j), j + 1)
            assert remainder == 0
            coefficients.append(coefficient)
        central = math.comb(n, n // 2)
        assert coefficients == coefficients[::-1]
        assert max(coefficients) == central and central >= n
        assert sum(coefficients) == 2**n
        assert (n + 1)**n < n**(n + 1)  # Certifies all bases b >= n.
        minima[n] = central + 1

    overflow_pairs = leading_passes = active_bases = hits = 0
    last_active_base = None
    for base in range(2, max_n):
        # The ratio (1+1/base)**n increases with n.  This exact endpoint
        # comparison can therefore discard this base for every n <= max_n.
        if (base + 1)**max_n < base**(max_n + 1):
            continue
        active_bases += 1
        last_active_base = base
        value, limit, top = (base + 1)**4, base**5, base**4
        for n in range(4, max_n + 1):
            if base < n and value >= limit:
                overflow_pairs += 1
                top = max(top, limit)
                while top * base <= value:
                    top *= base
                last = value % base
                assert last == 1
                if value // top == last:
                    leading_passes += 1
                    if palindrome(value, base, top):
                        hits += 1
                        minima[n] = min(minima[n], base)
            value *= base + 1
            limit *= base

    # Independent direct enumeration: test every base through the first
    # literal palindrome, without either the no-overflow or leading filter.
    independent_pairs = 0
    for n in range(4, min(max_n, independent_max_n) + 1):
        for base in range(2, math.comb(n, n // 2) + 2):
            independent_pairs += 1
            if literal_palindrome((base + 1)**n, base):
                assert base == minima[n], (n, base, minima[n])
                break
        else:
            raise AssertionError(("no witness", n))

    rows = "".join(f"{n},{minima[n]}\n" for n in range(4, max_n + 1))
    exceptions = [[n, b] for n, b in minima.items()
                  if b != math.comb(n, n // 2) + 1]
    total_pairs = (max_n - 2) * (max_n - 1) // 2 - 1
    result = {
        "n_range": [4, max_n],
        "rows": len(minima),
        "explicit_base_range": "2 <= b < n",
        "explicit_pairs": total_pairs,
        "pairs_excluded_by_no_overflow": total_pairs - overflow_pairs,
        "overflow_pairs_tested": overflow_pairs,
        "active_bases": active_bases,
        "largest_active_base": last_active_base,
        "leading_digit_survivors": leading_passes,
        "palindrome_hits_below_n": hits,
        "exceptions": exceptions,
        "independent_n_range": [4, min(max_n, independent_max_n)],
        "independent_literal_pairs": independent_pairs,
        "sha256_ascii_n_comma_minimum_newline": hashlib.sha256(
            rows.encode("ascii")).hexdigest(),
        "seconds": round(time.perf_counter() - started, 3),
    }
    print(json.dumps(result, indent=2))
    return not exceptions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=2000)
    parser.add_argument("--independent-max-n", type=int, default=20)
    args = parser.parse_args()
    if args.max_n < 4 or args.independent_max_n < 4:
        parser.error("both bounds must be at least 4")
    raise SystemExit(0 if verify(args.max_n, args.independent_max_n) else 1)
