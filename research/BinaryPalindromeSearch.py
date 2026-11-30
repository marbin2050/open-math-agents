#!/usr/bin/env python3
"""Rigorous finite sieve for binary-palindromic powers 3**n, n >= 4.

No binary floating-point arithmetic enters the sieve. Decimal.ln is correctly
rounded (ROUND_HALF_EVEN); one ulp on either side encloses its exact value.
All subsequent divisions/multiplications round outward. Thus A/2**160 <=
log2(3) <= B/2**160 rigorously. The phase n*A mod 2**160 differs from the
true phase by at most n*(B-A) fixed-point units, with circular wrap allowed.

Modulo 2**w, check 3**P == 1 for P=2**(w-2). Write n=r+P*j. The low w bits
depend only on r. If their reversed word is C, a palindrome's fractional
log2 phase lies in [log2(C)-(w-1), log2(C+1)-(w-1)). Sort the approximate
phases j*P*A modulo 2**160, and query outward enclosures of these intervals
for every r. Recheck survivors using a longer exact low word and fresh
outward logarithmic bounds. Closed, widened intervals retain boundaries.

Full integer tests handle short exponents and any feasible final survivors;
larger survivors are explicitly unresolved. Only an empty unresolved list
and no actual palindromes establish exclusion for the complete stated range.
This is a reproducible Python calculation, not a Lean certificate.

Python 3.8+, standard library. Example:
  python BinaryPalindromeSearch.py --max-n 10000000000
Decimal rounding specification: https://docs.python.org/3/library/decimal.html
"""

import argparse
from bisect import bisect_left, bisect_right
from decimal import Decimal, localcontext, ROUND_FLOOR, ROUND_CEILING
from functools import lru_cache
import hashlib
import json
import struct
import time

PRECISION = 80
SCALE_BITS = 160
SCALE = 1 << SCALE_BITS
MAX_PHASE_RECORDS = 2_000_000
MAX_FULL_N = 1_000_000


def ln_bounds(integer):
    with localcontext() as ctx:
        ctx.prec = PRECISION
        middle = Decimal(integer).ln()
        ulp = Decimal(1).scaleb(middle.adjusted() - PRECISION + 1)
        ctx.rounding = ROUND_FLOOR
        lower = middle - ulp
        ctx.rounding = ROUND_CEILING
        upper = middle + ulp
    return lower, upper


LN2_LOWER, LN2_UPPER = ln_bounds(2)
assert LN2_LOWER > 0


@lru_cache(maxsize=200_000)
def log2_bounds(integer):
    """Integer lower/upper bounds for SCALE * log2(integer)."""
    lower, upper = ln_bounds(integer)
    with localcontext() as ctx:
        ctx.prec = PRECISION
        ctx.rounding = ROUND_FLOOR
        lo = int((lower / LN2_UPPER * SCALE).to_integral_value())
        ctx.rounding = ROUND_CEILING
        hi = int((upper / LN2_LOWER * SCALE).to_integral_value())
    return lo, hi


ALPHA_LOWER, ALPHA_UPPER = log2_bounds(3)
ALPHA_WIDTH = ALPHA_UPPER - ALPHA_LOWER
assert ALPHA_WIDTH >= 0


def reversed_word(word, width):
    return int(format(word, f"0{width}b")[::-1], 2)


def word_window(word, width):
    lower = log2_bounds(word)[0] - (width - 1) * SCALE
    upper = log2_bounds(word + 1)[1] - (width - 1) * SCALE
    return lower, upper


def circular_intervals(lower, upper):
    """Closed integer intervals modulo SCALE, with no duplicated residues."""
    length = upper - lower
    assert length >= 0
    if length >= SCALE - 1:
        return [(0, SCALE - 1)]
    start = lower % SCALE
    end = start + length
    if end < SCALE:
        return [(start, end)]
    return [(start, SCALE - 1), (0, end - SCALE)]


def in_circular_interval(phase, lower, upper):
    return (phase - lower) % SCALE <= upper - lower


def candidates(max_n, width, verify_bits):
    period = 1 << (width - 2)
    modulus = 1 << width
    assert pow(3, period, modulus) == 1  # Exact certificate of suffix period.
    phase_count = max_n // period + 1
    if phase_count > MAX_PHASE_RECORDS:
        raise ValueError("too many phase records; increase --width or reduce --max-n")
    ordered = sorted(((j * period * ALPHA_LOWER) % SCALE, j)
                     for j in range(phase_count))
    phases = [item[0] for item in ordered]
    indices = [item[1] for item in ordered]
    del ordered
    error = max_n * ALPHA_WIDTH
    first = []
    suffix = 1
    for residue in range(min(period, max_n + 1)):
        word = reversed_word(suffix, width)
        lower, upper = word_window(word, width)
        shift = residue * ALPHA_LOWER % SCALE
        for lo, hi in circular_intervals(lower - error - shift, upper - shift):
            left, right = bisect_left(phases, lo), bisect_right(phases, hi)
            for index in range(left, right):
                n = residue + period * indices[index]
                # n >= verify_bits guarantees enough digits: 3**n >= 2**n.
                if max(4, verify_bits) <= n <= max_n:
                    first.append(n)
        suffix = suffix * 3 % modulus
    first.sort()
    assert len(first) == len(set(first))

    final = []
    for n in first:
        word = reversed_word(pow(3, n, 1 << verify_bits), verify_bits)
        lower, upper = word_window(word, verify_bits)
        phase = n * ALPHA_LOWER % SCALE
        if in_circular_interval(phase, lower - n * ALPHA_WIDTH, upper):
            final.append(n)
    return first, final, {"period": period, "phase_records": phase_count}


def literal_palindrome(n):
    digits = format(pow(3, n), "b")
    return digits == digits[::-1]


def self_check(bound):
    """Compare both candidate sets against literal leading/trailing bits."""
    width, verify_bits = 8, 12
    first, final, _ = candidates(bound, width, verify_bits)
    expected_first, expected_final = [], []
    value = pow(3, verify_bits)
    for n in range(verify_bits, bound + 1):
        for bits, output in [(width, expected_first), (verify_bits, expected_final)]:
            leading = value >> (value.bit_length() - bits)
            trailing = value % (1 << bits)
            if leading == reversed_word(trailing, bits):
                output.append(n)
        value *= 3
    assert set(expected_first) <= set(first)
    assert set(expected_final) <= set(final)
    assert [n for n in range(1, bound + 1) if literal_palindrome(n)] == [1, 2, 3]
    return {"max_n": bound, "width": width, "verify_bits": verify_bits,
            "literal_first_candidates": len(expected_first),
            "literal_final_candidates": len(expected_final),
            "outward_extra_first": len(first) - len(expected_first),
            "outward_extra_final": len(final) - len(expected_final)}


def digest(exponents):
    h = hashlib.sha256()
    for n in exponents:
        h.update(struct.pack("<Q", n))
    return h.hexdigest()


def run(args):
    started = time.perf_counter()
    check = self_check(args.self_check)
    first, final, stats = candidates(args.max_n, args.width, args.verify_bits)
    found = [n for n in range(4, min(args.max_n + 1, args.verify_bits))
             if literal_palindrome(n)]
    unresolved = []
    for n in final:
        if n > MAX_FULL_N:
            unresolved.append(n)
        elif literal_palindrome(n):
            found.append(n)
    result = {"n_range": [4, args.max_n], "width": args.width,
              "verify_bits": args.verify_bits, "decimal_precision": PRECISION,
              "scale_bits": SCALE_BITS, "alpha_lower_numerator": ALPHA_LOWER,
              "alpha_upper_numerator": ALPHA_UPPER, **stats,
              "literal_short_range": [4, min(args.max_n, args.verify_bits - 1)],
              "first_candidates": len(first), "final_candidates": len(final),
              "first_candidates_sha256_le_uint64": digest(first),
              "final_candidates_sha256_le_uint64": digest(final),
              "palindromic_exponents": found, "unresolved": unresolved,
              "certified_no_palindromes": not found and not unresolved,
              "self_check": check,
              "seconds": round(time.perf_counter() - started, 3)}
    print(json.dumps(result, indent=2))
    return 2 if unresolved else 1 if found else 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=10**10)
    parser.add_argument("--width", type=int, default=18)
    parser.add_argument("--verify-bits", type=int, default=64)
    parser.add_argument("--self-check", type=int, default=10_000)
    args = parser.parse_args()
    if not (4 <= args.max_n < 2**64 and 4 <= args.width <= 22
            and args.width <= args.verify_bits <= 128 and args.self_check >= 12):
        parser.error("invalid bounds or word widths")
    raise SystemExit(run(args))
