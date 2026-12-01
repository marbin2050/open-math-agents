"""Exact bounded checks for JumpUpperPower.md; Python standard library only.

Default: complete all positive shifts h<=100, using the proved bound
n<=(h+1)^3. Also inspect every possible upper proper-prime-power partner
of every 2<=n<=101^3, without bounding that partner or its shift.
No floating-point primality tests or heuristic factoring are used.
"""

from array import array
from math import gcd, isqrt
from time import perf_counter
import argparse


def trial_values(n):
    """Independent exact trial factorization: phi, sigma, factorization."""
    remaining = n
    phi = n
    sigma = 1
    factors = []
    p = 2
    while p * p <= remaining:
        if remaining % p == 0:
            exponent = 0
            while remaining % p == 0:
                remaining //= p
                exponent += 1
            factors.append((p, exponent))
            phi -= phi // p
            sigma *= (p ** (exponent + 1) - 1) // (p - 1)
        p += 1
    if remaining > 1:
        factors.append((remaining, 1))
        phi -= phi // remaining
        sigma *= remaining + 1
    return phi, sigma, factors


def run(max_shift):
    started = perf_counter()
    bound = (max_shift + 1) ** 3
    phi = array("I", range(bound + 1))
    sigma = array("I", [0]) * (bound + 1)
    primes = []
    for p in range(2, bound + 1):
        if phi[p] == p:
            primes.append(p)
            for n in range(p, bound + 1, p):
                phi[n] -= phi[n] // p
    for d in range(1, bound + 1):
        for n in range(d, bound + 1, d):
            sigma[n] += d

    checked = min(bound, 10000)
    for n in range(1, checked + 1):
        ph, sig, factors = trial_values(n)
        assert phi[n] == ph and sigma[n] == sig
        if n == 1:
            continue
        deficit = n * n - ph * sig
        excess = ph + sig - 2 * n
        if len(factors) == 1:
            p, e = factors[0]
            assert deficit == p ** (e - 1) < n
        else:
            assert deficit > n and excess >= 2
            assert (excess == 2) == (
                len(factors) == 2 and all(e == 1 for p, e in factors)
            )
        for p, e in factors:
            assert deficit * p ** (e + 1) >= n * n
    for n in range(1, min(bound, 300) + 1):
        assert phi[n] == sum(gcd(n, j) == 1 for j in range(1, n + 1))
        assert sigma[n] == sum(d for d in range(1, n + 1) if n % d == 0)
    print("INDEPENDENT_TRIAL_AND_INVARIANT_CHECKS", checked, "PASSED")

    # A=q^(k-1)>1 determines q and k uniquely. Thus all possible upper
    # proper-prime-power partners occur in this exact dictionary lookup.
    powers = {}
    for q in primes:
        a = q
        k = 2
        while a <= bound:
            assert a not in powers
            powers[a] = q, k
            a *= q
            k += 1

    candidates = 0
    all_hits = []
    for n in range(2, bound + 1):
        a = n - phi[n]
        if a not in powers:
            continue
        q, k = powers[a]
        upper = q * a
        if upper <= n:
            continue
        candidates += 1
        if sigma[n] - n == (upper - 1) // (q - 1):
            h = upper - n
            assert q ** k == upper
            assert a * (q - 1) == phi[n] + h
            assert (q ** (k + 1) - 1) // (q - 1) == sigma[n] + h
            all_hits.append((n, h, q, k))
    fixed_hits = [hit for hit in all_hits if hit[1] <= max_shift]
    print("INCLUSIVE_N_BOUND", bound)
    print("ALL_SHIFT_UPPER_POWER_CANDIDATES", candidates)
    print("ALL_SHIFT_UPPER_POWER_HITS", all_hits)
    print("FIXED_SHIFT_HITS", fixed_hits)

    if fixed_hits:
        raise SystemExit("The claimed bounded exclusion failed")
    print("COMPLETE_FIXED_SHIFT_RANGE", f"1:{max_shift}", "NO_UPPER_POWER_PAIRS")
    print("SUCCESS seconds", round(perf_counter() - started, 3))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-shift", type=int, default=100)
    args = parser.parse_args()
    if not 1 <= args.max_shift <= 100:
        parser.error("this bounded checker supports 1<=--max-shift<=100")
    run(args.max_shift)
