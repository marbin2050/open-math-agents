"""Exact finite certificate for seven 3-power cofactor families of A235334.

Large integers are never factored or submitted to a primality oracle.
The companion proof supplies the complete bounded candidate-divisor list.
Python 3 standard library only.
"""

from math import isqrt
from time import perf_counter

FAMILIES = (1, 2, 4, 5, 7, 8, 10)
EXPECTED_LAST = (19, 39, 58, 64, 74, 78, 84)
EXPECTED_ELIGIBLE = (2, 27, 37, 27, 23, 42, 41)


def square(n):
    return isqrt(n) ** 2 == n


def factor(n):
    """Trial division, used only when t <= 4*u^2 <= 400."""
    factors = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def tiny_case(u, e, t):
    A, B = 2 * t * t - 1, 2 * t * t + 1
    fa, fb = factor(A), factor(B)
    assert A == product_factors(fa) and B == product_factors(fb)
    factors = fa.copy()
    for p, k in fb.items():
        factors[p] = factors.get(p, 0) + k
    divisors = [1]
    for p, k in factors.items():
        divisors = [d * p**j for d in divisors for j in range(k + 1)]
    n = A * B
    bad = next(((d, n // d) for d in sorted(divisors)
                if not square(d + n // d)), None)
    primeA = list(fa.values()) == [1]
    primeB = list(fb.values()) == [1]
    assert (bad is None) == (primeA and primeB), (u, e, t, bad)
    print("tiny", u, e, t, "A", fa, "B", fb,
          "property", bad is None, "nonsquare_pair", bad, flush=True)


def product_factors(factors):
    result = 1
    for p, k in factors.items():
        result *= p**k
    return result


def main():
    started = perf_counter()
    total_tests = total_eligible = tiny_count = 0
    for u, expected_last, expected_eligible in zip(
            FAMILIES, EXPECTED_LAST, EXPECTED_ELIGIBLE):
        limit = 2**31 * u**32
        e, S, eligible, tests = 1, 3, 0, 0
        while u * S <= limit:
            t = u * S
            if S <= 4 * u:
                tiny_case(u, e, t)
                tiny_count += 1
            else:
                A, B = 2 * t * t - 1, 2 * t * t + 1
                root = isqrt(A)
                g2 = 9
                for a in range(1, e):
                    cap = min(6 * u**4, (root + 1) // g2)
                    for c in range(2, cap + 1, 6):
                        for d in (c * g2 - 1, c * g2 + 1):
                            if not 1 < d <= root:
                                continue
                            tests += 1
                            if A % d:
                                continue
                            eligible += 1
                            q = A // d
                            assert not (square(d + B * q) and square(q + B * d)), (
                                "unresolved candidate", u, e, t, a, c, d)
                    g2 *= 9
            e += 1
            S *= 3
        assert e - 1 == expected_last, (u, e - 1)
        assert eligible == expected_eligible, (u, eligible)
        total_tests += tests
        total_eligible += eligible
        print("family", u, "last_e", e - 1, "divisor_tests", tests,
              "eligible_divisors", eligible, "both_squares", 0, flush=True)
    assert tiny_count == 15 and total_eligible == 199
    print("SUCCESS", "tiny_cases", tiny_count, "divisor_tests", total_tests,
          "eligible_divisors", total_eligible, "both_squares", 0)
    print("seconds", round(perf_counter() - started, 3))


if __name__ == "__main__":
    main()
