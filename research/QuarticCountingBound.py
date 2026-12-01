"""Finite checks accompanying QuarticCountingBound.md; no dependencies."""

from fractions import Fraction
from math import gcd, isqrt


def square_residues(modulus):
    return {x * x % modulus for x in range(modulus)}


odd = [d for d in range(1, 32, 2)
       if (d + 3 * pow(d, -1, 32)) % 32 in square_residues(32)]
even = [d for d in range(1, 64, 2)
        if (d - pow(d, -1, 64)) % 64 in square_residues(64)]
assert odd == [1, 3, 17, 19]
assert even == [1, 7, 9, 31, 33, 39, 41, 63]
assert 3 * 3 % 16 not in {1, 3}
assert all(a * b % 64 not in even
           for a in {9, 41} for b in {9, 41})
print("odd divisor residues mod 32:", odd)
print("even divisor residues mod 64:", even)

for modulus, expected in [(1296, Fraction(215, 108)),
                          (2592, Fraction(431, 216))]:
    phi = sum(gcd(a, modulus) == 1 for a in range(modulus))
    kappa = 2 - Fraction(4, phi)
    assert kappa == expected
    print("modulus, phi, kappa:", modulus, phi, kappa)

tested = 0
for q in range(3, 2000, 2):
    if any(q % d == 0 for d in range(2, isqrt(q) + 1)):
        continue
    rho = sum((4 * t**4 - 1) % q == 0 for t in range(q))
    assert rho == {1: 4, 3: 2, 5: 0, 7: 2}[q % 8]
    tested += 1
print("root-count checks on odd primes below 2000:", tested)
print("SUCCESS (finite checks only; see manuscript for universal proofs).")
