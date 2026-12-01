"""Exact root-profile exhaustion for t=3*p**e, p odd prime, p!=3.

Replays the frozen odd-S unit-branch certificate in QuarticThreeTimesPrime.py.
Only Python's standard library is needed; no large candidate is primality-tested.
"""

from collections import defaultdict
from math import isqrt
from pathlib import Path
import runpy
from time import perf_counter


LIMIT = 6**31
COEFFICIENT_MAX = 486


def primes_through(n):
    flags = bytearray(b"\x01") * (n + 1)
    flags[0:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p*p:n+1:p] = b"\x00" * ((n-p*p)//p+1)
    return [p for p in range(2, n + 1) if flags[p]]


def root_profiles():
    largest_base = isqrt(isqrt(LIMIT))
    assert largest_base**4 <= LIMIT < (largest_base+1)**4
    primes = primes_through(largest_base)
    stats = defaultdict(lambda: [0, 0, 0, 0])
    survivors, hits = [], []
    assert 5**34 <= LIMIT < 5**35

    def inspect(p, e, S):
        assert p >= 5 and S == p**e
        a_value, b_value = 18*S*S-1, 18*S*S+1
        cutoff = isqrt(a_value)
        row = stats[e]
        row[0] += 1
        G = p*p
        for a in range(1, e//2 + 1):
            assert G == p**(2*a)
            cmax = min(COEFFICIENT_MAX, (cutoff+1)//G)
            for c in range(2, cmax+1, 2):
                if c % p == 0:
                    continue
                for sign in (-1, 1):
                    d = c*G + sign
                    if d > cutoff:
                        continue
                    assert 1 < d and d*d <= a_value
                    row[1] += 1
                    if a_value % d:
                        continue
                    row[2] += 1
                    q = a_value // d
                    x2, y2 = d+b_value*q, q+b_value*d
                    left = isqrt(x2)**2 == x2
                    right = isqrt(y2)**2 == y2
                    hits.append((p, e, a, c, sign, d, left, right))
                    if left and right:
                        row[3] += 1
                        survivors.append((p, e, a, c, sign, d, q))
            G *= p*p

    # Exact small-exponent norm bounds: p<=22 for e=2, p<=486 for e=3.
    for p in primes:
        if p >= 5 and p <= 22:
            inspect(p, 2, p*p)
        if p >= 5 and p <= 486:
            inspect(p, 3, p**3)

    # All higher exponents left by the uniform theorem, with exact comparisons.
    for p in primes:
        if p < 5:
            continue
        e, S = 4, p**4
        while S <= LIMIT:
            inspect(p, e, S)
            S *= p
            e += 1

    assert not survivors, survivors
    totals = [sum(row[i] for row in stats.values()) for i in range(4)]
    assert totals == [92674, 50343644, 12, 0]
    assert stats[2] == [6, 24, 0, 0]
    assert stats[3] == [90, 36682, 0, 0]
    assert max(stats) == 34
    print(f"LIMIT={LIMIT}, LARGEST_E4_BASE={largest_base}")
    print("e base_exponent_pairs root_profile_tests divisor_hits both_squares")
    for e, row in sorted(stats.items()):
        print(e, *row)
    print("ROOT_TOTAL", *totals)
    print("MAX_EXPONENT", max(stats))
    print("DIVISOR_HITS p e a c sign d left_square right_square")
    for hit in hits:
        print(*hit)


if __name__ == "__main__":
    start = perf_counter()
    print("REPLAYING_FROZEN_UNIT_AND_SMALL_S_CERTIFICATE")
    runpy.run_path(str(Path(__file__).with_name("QuarticThreeTimesPrime.py")),
                   run_name="__main__")
    root_profiles()
    print(f"SUCCESS_ALL_PRIME_POWERS elapsed_seconds={perf_counter()-start:.6f}")
