# Odd-prime valuations for the Bessel recurrence A121965

Let `f(0)=0`, `f(1)=1`, and

```text
f(n+1) = n·f(n)−f(n−1).
```

This is [OEIS A121965](https://oeis.org/A121965). For the sequence `a` in
[OEIS A056921](https://oeis.org/A056921), the identity
`a(2k+1)=f(k+3)` connects the two recurrences. This note gives a handwritten
proof of an odd-prime lifting congruence and its consequences. It makes no
claim of a Lean formalization of this congruence, of priority, or of a full
solution of the A056921 conjecture. The separate
[divisibility note](RecurrenceDivisibility.md) records the checked mod-5
results and a 2-adic argument.

## The lifting theorem

Let `p` be an odd prime, let `r>0` be divisible by `p`, and write
`r=p^e u`, where `e=ν_p(r)≥1` and `p ∤ u`. Then

```text
ν_p(f(2r)) ≥ 2e−1,                                            (1)

f(2r)/p^(2e−1) ≡ (−1)^(r−1) u² · f(2p)/p        (mod p).      (2)
```

In particular, `p | f(2p)`, so the quotient on the right is an integer.
Set `C_p=(f(2p)/p) mod p`. The following alternatives are exact:

- If `p² ∤ f(2p)`, then `ν_p(f(2r))=2ν_p(r)−1` at every positive
  multiple `r` of `p`.
- If `p² | f(2p)`, then `ν_p(f(2r))≥2ν_p(r)` at every such `r`.

The converse in either alternative follows by taking `r=p`.

## Proof from the factorial sum

Michael Somos's 2014-01-28 contributions to the
[A121965 entry](https://oeis.org/A121965) include the finite sum

```text
f(n) = Σ(k=0..⌊(n−1)/2⌋) (−1)^k C(n,k),
C(n,k) = (n−1−k)!² / (k!²·(n−1−2k)!)                       (n≥1).
```

The coefficient is the integer
`binom(n−1−k,k)²·(n−1−2k)!`. Its recurrence
`C(n+1,k)=n C(n,k)+C(n−1,k−1)`, with coefficients outside their range
set to zero, verifies the formula: the interior identity reduces to
`n(n−2k)+k²=(n−k)²`, and the boundary `n=2k` has the two nonzero
coefficients equal to 1. The initial values are 0 and 1. A fuller
verification is included in the separate divisibility note.

For `n=2r`, substitute `k=r−1−j`. Define

```text
Q_j(r) = ∏(i=1..j)(r²−i²)²,       Q_0(r)=1,
A_j(r) = Q_j(r)/(2j+1)!,
S(r)   = Σ(j=0..r−1) (−1)^j A_j(r).
```

The factorial ratio `(r+j)!/(r−1−j)!` equals
`r·∏(i=1..j)(r²−i²)`, so the sum becomes

```text
f(2r) = (−1)^(r−1) r² S(r).                                  (3)
```

Work in `ℤ_(p)`, the rational numbers with denominator coprime to `p`.
Reduction modulo `p` is well-defined in this ring. We show that `pS(r)`
belongs to it and that its residue is independent of the positive
multiple `r` of `p`.

### Terms with j≥p

Consider `p≤j≤r−1`, and put `t=⌊j/p⌋≥1`. Every positive multiple
`i` of `p` with `i≤j` has both `r−i` and `r+i` divisible by `p`.
Both factors are nonzero, and their product is squared in `Q_j(r)`.
There are `t` such indices; hence

```text
ν_p(Q_j(r)) ≥ 4t.
```

Put `b=⌊(2j+1)/p⌋≤2t+1`. Legendre's formula gives

```text
ν_p((2j+1)!) = b+ν_p(b!)
             ≤ b+(b−1)/(p−1)
             ≤ (2t+1)+t
             = 3t+1 ≤ 4t.
```

Here `b≥1`, and the bound for `ν_p(b!)` follows from the usual digit-sum
form of Legendre's formula. We conclude that `A_j(r)∈ℤ_(p)`, so
`pA_j(r)≡0 (mod p)`. Every term beyond the first `p` therefore disappears
from `pS(r)` modulo `p`.

### Terms with j<p

For `0≤j<p`, the factorial `(2j+1)!` contains at most one factor of `p`.
Thus `pA_j(r)∈ℤ_(p)`. If the factorial is coprime to `p`, its residue
is zero. If its valuation is one, its residue is

```text
Q_j(r) · ((2j+1)!/p)^(-1)                     in the field ℤ/pℤ.
```

Since `r≡0 (mod p)`,

```text
Q_j(r) ≡ (j!)^4 (mod p).
```

Consequently, in both cases `pA_j(r)≡pA_j(p) (mod p)`. All these indices
occur in both sums, because `r≥p`. The preceding two parts now give

```text
pS(r) ≡ pS(p) = f(2p)/p                       (mod p),        (4)
```

where (3) at `r=p` has positive sign because `p` is odd.

Finally, (3) and `r=p^e u` yield

```text
f(2r)/p^(2e−1) = (−1)^(r−1) u² · pS(r).
```

Its right side is `p`-integral. Since `f(2r)` is an integer, this proves
the divisibility in (1). Reducing it modulo `p` and applying (4) proves
(2). Because `u` and the sign are units modulo `p`, the two alternatives
in the theorem follow.

## The complete 3-adic valuation

At `p=3`, `f(6)=33`, so `C_3=11 mod 3=2` is nonzero. Moreover,

```text
f(n+6) ≡ −f(n) (mod 3).
```

This is a special case of the antiperiod in the
[@mrsirrisrm R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/24582).
It also follows directly: modulo 3 the recurrence's coefficients repeat
after three steps, and `(f(6),f(7))=(33,191)≡(0,−1)`. Recurrence uniqueness
then proves the displayed antiperiod at every nonnegative index.
The initial six residues are `0,1,1,1,2,1`, so `3 | f(n)` holds exactly
when `6 | n`.

Applying (1)–(2) with `n=2r` therefore gives, for every `n>0`,

```text
ν_3(f(n)) = 2ν_3(n)−1       if 6 | n,
          = 0              otherwise.                        (5)
```

For example, the original recurrence consequently satisfies

```text
ν_3(a(8j+3)) = 2ν_3(j+1)−1    if 3 | j+1,
            = 0              otherwise                       (j≥0),
```

by `a(8j+3)=f(4(j+1))`.

## Seed values and scope of verification

Some exact seed computations are:

| p | C_p modulo p | ν_p(f(2p)) |
|---|---:|---:|
| 3 | 2 | 1 |
| 5 | 3 | 1 |
| 7 | 5 | 1 |
| 13 | 0 | 2 |
| 41 | 0 | 2 |

In particular, the exact lower-bound equality for every odd prime would
be false: the seeds at 13 and 41 already give the higher-valuation
alternative. Iterating the defining recurrence with exact integers also
verified (1)–(2) for the 24 odd primes through 97 and `r/p=1,...,24`
(576 cases), and (5) for `n=1,...,4656`. These finite checks illustrate
the theorem and are separate from its proof. No Lean check of the
odd-prime theorem is claimed here.

## Earlier literature and priority

The sum and the sequence identification are prior material; the formula
is explicitly credited to Somos above. The related
[OEIS A058797 entry](https://oeis.org/A058797), whose values are `f(n+1)`,
also points to D. H. Lehmer,
[“Arithmetical periodicities of Bessel functions”](https://doi.org/10.2307/1968107),
*Annals of Mathematics* 33 (1932), 143–150, and places that sequence on
page 150. This is directly relevant earlier work on the arithmetic of
the recurrence.

A bounded search of the Bessel/Lommel and divisibility literature did
not establish whether the precise normalized congruence (2) already
appears there. In particular, the full text of Lehmer's paper could not
be retrieved through the consulted access routes, so comparison with
its results remains unresolved. This note presents an elementary proof
and makes no claim that the theorem is new.
