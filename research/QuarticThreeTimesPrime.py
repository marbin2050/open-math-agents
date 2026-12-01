"""Exact exhaustion for the A235334 family t=3p, p an odd prime.

Large candidate parameters are NOT primality-tested: including composite
parameters only enlarges the exclusion search. Uses Python's standard library.
"""

from math import gcd, isqrt, prod
from time import perf_counter


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factor(n):
    original, out, d = n, {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    assert prod(p**a for p, a in out.items()) == original
    return out


def all_divisors(factors):
    values = [1]
    for p, a in factors.items():
        values = [d * p**j for d in values for j in range(a + 1)]
    return values


def tiny_cases():
    passing, pairs = [], 0
    for p in (3, 5, 7, 11):
        t = 3 * p
        a, b = 2*t*t-1, 2*t*t+1
        fa, fb = factor(a), factor(b)
        assert gcd(a, b) == 1
        n = a * b
        failure = None
        for d in all_divisors({**fa, **fb}):
            q = n // d
            if d <= q:
                pairs += 1
                if isqrt(d + q)**2 != d + q and failure is None:
                    failure = (d, q, d + q)
        property_holds = failure is None
        assert property_holds == (prime(a) and prime(b))
        if property_holds:
            passing.append(p)
        print(f"TINY p={p}, t={t}, A={fa}, B={fb}, "
              f"P={property_holds}, first_failure={failure}")
    assert passing == [7]
    assert pairs == 14
    print(f"TINY_TOTAL unordered_pairs={pairs}, passing_parameters={passing}")


def exhaust():
    ds = [d for d in range(3, 487, 2) if prime(d)]
    assert len(ds) == 91
    bounds = {}
    for d in ds:
        terms = []
        for m in range(1, 27):
            error = abs(m*m*d-81)
            assert error != 0
            terms.append((432*d*d // error, m))
        bounds[d] = max(terms)
    assert max((limit, d, m) for d, (limit, m) in bounds.items()) == (1488024, 83, 1)

    # Method 1: every modular root, lifted to the odd progression modulo 2d.
    fast, eligible = set(), []
    for d in ds:
        roots = [r for r in range(d) if (18*r*r-1) % d == 0]
        assert len(roots) in (0, 2)
        if roots:
            eligible.append(d)
        for r in roots:
            residue = r if r % 2 else r+d
            first = 13 + (residue-13) % (2*d)
            for p in range(first, bounds[d][0]+1, 2*d):
                a = 18*p*p-1
                assert a % d == 0
                if d*d <= a:
                    fast.add((d, p))
    assert len(eligible) == 44
    assert max((bounds[d][0], d, bounds[d][1]) for d in eligible) == (1348056, 79, 1)

    # Method 2: scan EVERY odd parameter for EVERY small prime d, without
    # using the roots or the list of eligible d from Method 1.
    slow, scans = set(), 0
    for d in ds:
        for p in range(13, bounds[d][0]+1, 2):
            scans += 1
            a = 18*p*p-1
            if a % d == 0 and d*d <= a:
                slow.add((d, p))
    assert fast == slow
    assert len(fast) == 58110

    left_squares = right_squares = 0
    survivors = []
    for d, p in sorted(fast):
        a, b = 18*p*p-1, 18*p*p+1
        q = a // d
        assert d*q == a and d <= q
        x2, y2 = d+b*q, q+b*d
        left = isqrt(x2)**2 == x2
        right = isqrt(y2)**2 == y2
        left_squares += left
        right_squares += right
        if left and right:
            survivors.append((d, p, q, isqrt(x2), isqrt(y2)))
    assert not survivors, survivors
    print(f"SMALL_PRIMES={len(ds)}, MODULARLY_ELIGIBLE={len(eligible)}")
    print(f"MAX_BOUND_ALL_D=(1488024,83,1), MAX_BOUND_ELIGIBLE=(1348056,79,1)")
    print(f"INDEPENDENT_ODD_SCAN_TESTS={scans}, CANDIDATE_PAIRS={len(fast)}")
    print(f"LEFT_SQUARES={left_squares}, RIGHT_SQUARES={right_squares}, BOTH={len(survivors)}")


if __name__ == "__main__":
    start = perf_counter()
    tiny_cases()
    exhaust()
    print(f"SUCCESS elapsed_seconds={perf_counter()-start:.6f}")
