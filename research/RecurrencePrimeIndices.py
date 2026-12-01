"""Exact bounded checks for the handwritten prime-index identities; Python stdlib."""

from math import isqrt
from time import perf_counter


def f_mod(n, modulus):
    a, b = 0, 1
    for k in range(1, n):
        a, b = b, (k * b - a) % modulus
    return 0 if n == 0 else b % modulus


def index_pair(p):
    a, b = 0, 1
    first = None
    for n in range(2, 3 * p):
        a, b = b, ((n // 2 if n % 2 == 0 else 1) * b + a) % p
        if n == p - 1:
            first = b
    return first, b


def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


start = perf_counter()
primes = [p for p in range(3, 1001, 2)
          if all(p % d for d in range(2, isqrt(p) + 1))]
lifting_cases = 0
filtered = 0
for p in primes:
    raw_seed = f_mod(2 * p, p ** 3)
    assert raw_seed % p == 0
    seed = raw_seed // p
    middle = f_mod(p, p)
    h = (p - 1) // 2
    x, y = f_mod(h + 1, p), f_mod(h, p)
    first, third = index_pair(p)
    assert (seed + middle) % p == 0
    assert (middle - (-1) ** h * (x * x + y * y)) % p == 0
    assert (4 * first + 3 * x + 2 * y) % p == 0
    assert (4 * third + (-1) ** h * (2 * x - 3 * y)) % p == 0
    d = 13 * (-1) ** h * middle % p
    assert (16 * (first * first + third * third) - d) % p == 0
    if p % 4 == 3:
        assert middle and seed % p
    if pow(d, h, p) != 1:
        assert first and third
        filtered += 1
    if not middle:
        assert first and third
        print("zero seed", p, "f(2p) mod p^3", f_mod(2 * p, p ** 3))
    if p >= 5:
        multipliers = list(range(1, 9))
        if p in (13, 41):
            multipliers += [p, p * p]
        for m in multipliers:
            r = p * m
            e = valuation(r, p)
            u = r // p ** e
            residue = f_mod(2 * r, p ** (2 * e + 1))
            assert residue % p ** (2 * e - 1) == 0
            normalized = residue // p ** (2 * e - 1)
            assert (normalized - (-1) ** (r - 1) * u * u * seed) % (p * p) == 0
            if p in (13, 41):
                assert normalized % p == 0 and normalized % (p * p) != 0
            lifting_cases += 1

print("odd primes <=1000:", len(primes))
print("prime-square lifting cases:", lifting_cases)
print("square-class filter rejects:", filtered)
print("elapsed seconds:", round(perf_counter() - start, 3))
