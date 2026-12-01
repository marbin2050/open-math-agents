#!/usr/bin/env python3
"""Independent exact five-solution certificate for OEIS A354516.

Python 3 standard library only. Ordinary trial division proves every
factorization and every primality assertion used here. No search needed.
"""
from math import prod


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def factor(n):
    require(n >= 1, 'Expected a positive integer.')
    result = []
    q = 2
    while q * q <= n:
        exponent = 0
        while n % q == 0:
            n //= q
            exponent += 1
        if exponent:
            result.append((q, exponent))
        q = 3 if q == 2 else q + 2
    if n > 1:
        result.append((n, 1))
    return result


def main():
    primes = [1181, 1997, 8389, 11483, 20357]
    k = prod(primes)
    require(k == 4624952730176985163, 'Incorrect decimal product.')
    require(factor(k) == [(p, 1) for p in primes], 'Incorrect complete factorization of k.')
    require(all(factor(p) == [(p, 1)] for p in primes), 'A listed factor is not prime.')
    solutions = []
    print('k =', k)
    print('Complete prime factorization:', factor(k))
    for p in primes:
        m = k + p
        fm = factor(m)
        require(prod(q**e for q, e in fm) == m, 'Incorrect m factorization.')
        require(fm[-1][0] == p and m - p == k, 'Not a valid original-definition solution.')
        quotient = k // p + 1
        fq = factor(quotient)
        require(fq[-1][0] <= p, 'Complementary smoothness failed.')
        print('p={} m={} quotient={} quotient_factors={}'.format(p, m, quotient, fq))
        print('  direct m_factors={}'.format(fm))
        solutions.append(m)
    require(len(set(solutions)) == 5, 'Solutions are not distinct.')
    # Completeness: any solution has p=gpf(m) prime, p|k and m=k+p.
    # The complete factorization above gives precisely these five possible p.
    print('SUCCESS: exactly five solutions; no probabilistic or external computations.')


if __name__ == '__main__':
    main()
