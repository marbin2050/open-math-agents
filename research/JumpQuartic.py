"""Exact local certificates for the A056777 cubic; Python standard library only.

Run: python JumpQuartic.py
This is a residue-class calculation, not a proof of the open global child.
"""

from collections import Counter
from time import perf_counter


def add(a, b):
    out = a.copy()
    for m, c in b.items():
        out[m] = (out.get(m, 0) + c) % 27
    return {m: c for m, c in out.items() if c}


def scale(a, k):
    return {m: k * c % 27 for m, c in a.items() if k * c % 27}


def mul(a, b):
    out = {}
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            m = i + k, j + l
            out[m] = (out.get(m, 0) + c * d) % 27
    return {m: c for m, c in out.items() if c}


def power(a, n):
    out = {(0, 0): 1}
    for _ in range(n):
        out = mul(out, a)
    return out


def coefficient_certificate():
    one = {(0, 0): 1}
    p = {(0, 0): 7, (1, 0): 9}
    q = {(0, 0): 2, (0, 1): 3}
    p2, p3, p4 = (power(p, k) for k in (2, 3, 4))
    L = add(mul(q, add(add(p2, p), one)),
            add(add(scale(p3, 2), p2), add(p, one)))
    E = add(mul(q, add(add(scale(p3, 2), p2), add(p, one))),
            add(add(scale(p4, 2), p2), add(p, scale(one, -1))))
    Z = add(mul(p4, q), scale(one, 12))
    D = add(add(mul(power(L, 2), power(E, 2)), scale(power(E, 3), -8)),
            add(scale(mul(power(L, 3), Z), -8),
                add(scale(power(Z, 2), -432), scale(mul(mul(L, E), Z), 72))))
    expected = {(1, 0): 18, (0, 2): 9, (0, 1): 9, (0, 0): 9}
    if D != expected:
        raise ArithmeticError(("coefficient certificate failed", D))
    print("Polynomial coefficient identity modulo 27: PASS")


def coefficients(p, q, modulus):
    half = pow(2, -1, modulus)
    L = q * (p*p+p+1) + 2*p**3+p*p+p+1
    E = q * (2*p**3+p*p+p+1) + 2*p**4+p*p+p-1
    Z = p**4*q+12
    return L*half % modulus, E*half % modulus, Z % modulus


def splits(p, q, modulus):
    S, E, Z = coefficients(p, q, modulus)
    roots = [a for a in range(modulus)
             if a % 3 and (((a-S)*a+E)*a-Z) % modulus == 0]
    for a in roots:
        for b in roots:
            c = (S-a-b) % modulus
            if (c % 3 and (a*b+a*c+b*c-E) % modulus == 0
                    and (a*b*c-Z) % modulus == 0):
                return True
    return False


def discriminant_square(p, q, modulus):
    S, E, Z = coefficients(p, q, modulus)
    delta = (S*S*E*E-4*E**3-4*S**3*Z-27*Z*Z+18*S*E*Z) % modulus
    # Independent square test; no square-root or factorization package.
    return delta in {r*r % modulus for r in range(modulus)}


def main():
    coefficient_certificate()
    print("k modulus split-pairs total-pairs predicted fraction")
    for k in range(2, 7):
        start = perf_counter()
        modulus = 3**k
        counts = Counter()
        total = count = 0
        for p in range(7, modulus, 9):
            for q in range(2, modulus, 3):
                total += 1
                split = splits(p, q, modulus)
                if k <= 4 and split != discriminant_square(p, q, modulus):
                    raise ArithmeticError(("split/discriminant mismatch", k, p, q))
                if split:
                    count += 1
                    counts[p] += 1
        r = k-2
        square_count = len({a*a % (3**r) for a in range(3**r)})
        closed = (3**(r+1) + (5 if r % 2 == 0 else 7)) // 8
        predicted = 3**(k-1) * square_count
        if square_count != closed or count != predicted:
            raise ArithmeticError(("count mismatch", k, count, predicted, square_count, closed))
        print(k, modulus, count, total, predicted, f"{count/total:.9f}",
              f"({perf_counter()-start:.3f}s)")
        if k == 3 and dict(counts) != {7: 9, 16: 6, 25: 3}:
            raise ArithmeticError(("modulo-27 projection mismatch", dict(counts)))
    print("All finite checks PASS. The unrestricted conjecture remains open.")


if __name__ == "__main__":
    main()
