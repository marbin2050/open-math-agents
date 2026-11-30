#!/usr/bin/env python3
"""Independently verify the A233566 prime-square witnesses through 1,000,000.

Requires Python 3 and SymPy: python -m pip install sympy
Run: python TotientCensusIndependent.py
This is finite computational corroboration, separate from a Lean proof.
"""
from array import array
from hashlib import sha256
from struct import Struct
from time import perf_counter

from sympy import isprime, primerange

LIMIT = 1_000_000
MAX_CANDIDATE = 571
EXPECTED = "eeb095710bcc64d117b05c94f1a7137a1b462ff176a903b00e4fba662924c4fe"


def main():
    started = perf_counter()
    spf = array("I", [0]) * (LIMIT + 1)
    for p in range(2, LIMIT + 1):
        if spf[p] == 0:
            spf[p] = p
            if p * p <= LIMIT:
                for m in range(p * p, LIMIT + 1, p):
                    if spf[m] == 0:
                        spf[m] = p
    phi = array("I", [0]) * (LIMIT + 1)
    phi[1] = 1
    for m in range(2, LIMIT + 1):
        p = spf[m]
        rest = m // p
        phi[m] = phi[rest] * (p if rest % p == 0 else p - 1)

    primes = tuple(int(p) for p in primerange(2, MAX_CANDIDATE + 1))
    row = Struct("<IIQ")
    digest = sha256()
    count = 0
    max_p = 0
    max_at = []
    for n in range(3, LIMIT + 1):
        witness = None
        for p in primes:
            if p >= n:
                break  # No remaining candidate satisfies the required p < n.
            q = p * p * phi[n - p] - 1
            if not 0 <= q < 2**64:
                raise RuntimeError(f"primality input outside deterministic range: n={n}, p={p}")
            if isprime(q):
                witness = (p, q)
                break
        if witness is None:
            raise RuntimeError(f"missing witness at n={n}; checked all primes p < n through {MAX_CANDIDATE}")
        p, q = witness
        digest.update(row.pack(n, p, q))
        count += 1
        if p > max_p:
            max_p, max_at = p, [n]
        elif p == max_p:
            max_at.append(n)

    actual = digest.hexdigest()
    if count != LIMIT - 2:
        raise RuntimeError(f"wrong row count: {count}")
    if (max_p, max_at) != (571, [428736]):
        raise RuntimeError(f"wrong maximum: p={max_p}, indices={max_at}")
    if actual != EXPECTED:
        raise RuntimeError(f"row hash mismatch: {actual}")
    print(f"VERIFIED rows={count} n=3..{LIMIT} max_p={max_p} unique_at={max_at[0]}")
    print(f"SHA256 <IIQ rows: {actual}")
    print(f"runtime_seconds={perf_counter() - started:.3f}")


if __name__ == "__main__":
    main()
