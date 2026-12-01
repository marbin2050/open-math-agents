"""Exact standard-library checks for the pure-three A235334 argument."""

from math import gcd, isqrt, prod
from time import perf_counter


def factor(n):
    original, factors, p = n, {}, 2
    while p * p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    assert prod(p**a for p, a in factors.items()) == original
    return factors


def divisors(factors):
    result = [1]
    for p, a in factors.items():
        result = [d * p**j for d in result for j in range(a + 1)]
    return result


def is_prime_from_factorization(factors):
    return len(factors) == 1 and next(iter(factors.values())) == 1


def check_actual_pairs():
    passing, pairs = [], 0
    for e in range(1, 13):
        t = 3**e
        a, b = 2 * t * t - 1, 2 * t * t + 1
        fa, fb = factor(a), factor(b)
        assert gcd(a, b) == 1
        factors = {**fa, **fb}
        n = a * b
        assert n == 4 * t**4 - 1
        failure = None
        for d in divisors(factors):
            q = n // d
            if d <= q:
                pairs += 1
                if isqrt(d + q) ** 2 != d + q and failure is None:
                    failure = (d, q, d + q)
        actual = failure is None
        predicted = is_prime_from_factorization(fa) and is_prime_from_factorization(fb)
        assert actual == predicted, (e, actual, predicted)
        if actual:
            passing.append(e)
        # Also check the specific pair constructions used by each direction.
        if not is_prime_from_factorization(fa):
            d, q = min(fa), a // min(fa)
            assert 1 < d <= q and d * d <= a
            assert d % 3 != q % 3
            x2, y2 = d + b * q, q + b * d
            assert x2 - y2 == 2 * t * t * (q - d)
            assert isqrt(x2) ** 2 != x2 or isqrt(y2) ** 2 != y2
        if not is_prime_from_factorization(fb):
            p, q = min(fb), b // min(fb)
            sums = [p + a * q, a * p + q]
            assert any(isqrt(s) ** 2 != s for s in sums)
        print(f"e={e}: A factors={fa}; B factors={fb}; "
              f"all pair sums square={actual}; first failure={failure}")
    assert passing == [1]
    print(f"All {pairs} unordered factor pairs checked for e=1..12; passing e={passing}.")


def check_closing_inequalities():
    tests = 0
    for g in range(3, 101):
        for t in (9*g*g, 9*g*g+1, 10*g*g, 30*g*g, 123*g*g):
            a, b = 2*t*t-1, 2*t*t+1
            for d in (2*g*g-1, 2*g*g+1):
                assert d*d <= a
                assert 4*(d+1) < t
                assert 17*g*g <= 9*d
                assert 4*b*b < 17*t**4
                # With q=A/d, x^2=(d^2+AB)/d, y^2=(A+Bd^2)/d:
                assert 16*(a+b*d*d) < d*d+a*b  # 4y < x
                assert 4*g*g*(d*d+a*b) < 9*d*t**4  # 2gx < 3t^2
                # Exact numerator of the ratio-comparison identity:
                assert ((d*d+1)*(d*d+a*b)-a*(a+b*d*d)
                        == d**4+d*d+2*a)
                tests += 1
    print(f"Closing inequalities: {tests} exact integer parameter tests; no floats.")


if __name__ == "__main__":
    start = perf_counter()
    check_actual_pairs()
    check_closing_inequalities()
    print(f"SUCCESS in {perf_counter()-start:.6f}s. "
          "These finite tests do not replace the proof for arbitrary e.")
