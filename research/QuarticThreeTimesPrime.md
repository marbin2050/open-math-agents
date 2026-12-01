# Prime factors in A235334 when t=3p

Let `P(n)` assert that `a+b` is a square for every pair of positive integers with `ab=n`. For an odd prime `p`, put

```text
t=3p,   A=18p²−1,   B=18p²+1,   n=AB=324p⁴−1.
```

**Theorem.** For every odd prime `p`, the property `P(n)` implies that `A` is prime. For every prime `p≡3 (mod 4)`, there is the full equivalence

```text
P(324p⁴−1) ⇔ 18p²−1 and 18p²+1 are prime.                 (1)
```

There is no upper bound on the prime parameter in this theorem. It does not assert infinitely many parameters with two prime factors, or resolve unrestricted [OEIS A235334](https://oeis.org/A235334). This family lies inside `3|t`; the previously known obstruction for `3∤t` does not settle it.

The proof uses the exponent-one estimates behind the [uniform odd-prime cofactor theorem](QuarticOddPrimeCofactor.md) and an exact finite exclusion, described fully below. The upper-factor implication is the existing [inert-norm result](QuarticInertUpper.lean). The finite calculation uses only Python's standard library and integer arithmetic. This is a written/computational proof, not a Lean formalization or an upstream checker verdict. No priority claim is made.

## 1. Reducing a composite lower factor to a small divisor

Assume `p>12`, `P(n)`, and composite `A`. Choose its least prime divisor `d`, and put `q=A/d≥d`. The equality `q=d` is impossible: in that case `A=d²`, and the factor pair `(d,dB)` gives a square `z²=2d(t²+1)`. Since `d` is an odd prime, `d|z` and `d|t²+1`. Together with `d²=2t²−1` this implies `d|3`, hence `d=3,t²=5`, impossible. Thus `q>d`.

The pairs `(d,Bq)` and `(q,Bd)` give positive even integers `x>y` satisfying

```text
x²=d+Bq,   y²=q+Bd,   d²≤A,
dx²=d²−1+4t⁴,   (x−y)(x+y)=2t²(q−d).                    (2)
```

Since `d≤√A<6p` and `p>12`, both `d−1` and `d+1` are below `p²`. If `p|d²−1`, exactly one has p-adic valuation 1. The first identity in (2) would then give `νₚ(dx²)=1`, because `νₚ(4t⁴)=4`, contradicting that `d` is a unit modulo `p` and `x²` is a square. Hence `p∤d²−1`, which also gives `p∤x` and `p∤y` by (2) and the analogous identity `dy²=d²−1+2t²(d²+1)`.

At least one of `x−y,x+y` is a unit modulo `p`, because their sum is `2x`. Their product is divisible by `p²`, so one of these positive even factors has the form

```text
C=2p²m,       m a positive integer.                       (3)
```

The elementary estimate

```text
(x+y)²≤2(x²+y²)=4(t²+1)(d+q)<16t²(t²+1)/d
```

and `C≤x+y` imply `d<324(1+t⁻²)<486`. Thus the hypothetical prime `d` belongs to the complete list of 91 odd primes at most 486.

## 2. A much smaller, exact parameter cutoff for each divisor

Put `K=9/√d`. As in the preceding uniform proof, equations (2) give

```text
x=(2t²/√d)(1+δ),   0≤δ≤1/(4t²),   y/x≤(d+1)/t.
```

Substitution in (3) gives `m=K(1+δ)(1±y/x)`. The preceding sum bound also gives `m<27`, while `K≤9`. Consequently

```text
|m−K|≤36d/t,
0<|m²d−81|≤1296d²/t.
```

The integer in the second line is nonzero because otherwise the prime `d` would occur to an odd exponent in the square `81=m²d`. As `t=3p`, every hypothetical counterexample therefore satisfies, for some `m∈{1,…,26}`,

```text
p ≤ floor(432d²/|m²d−81|).
```

Define the finite integer bound

```text
R_d = max_{1≤m≤26} floor(432d²/|m²d−81|).                 (4)
```

We also require `d|A`, equivalently `18p²≡1 (mod d)`, and `d²≤A`. The finite calculation checks every candidate satisfying these conditions for `13≤p≤R_d`. It deliberately includes composite odd parameter values and divisors that are not least factors; adding these cases preserves completeness for prime parameters and their least prime divisors.

## 3. Exact exhaustion and an independent enumeration

The standalone source [QuarticThreeTimesPrime.py](QuarticThreeTimesPrime.py) performs two enumerations:

1. For each of the 91 small primes `d`, compute every residue `r mod d` with `18r²≡1`. Lift it to the odd progression modulo `2d`, and enumerate that progression through `R_d`, retaining `d²≤18p²−1`.
2. Independently scan every odd integer `13≤p≤R_d` for every one of the 91 primes, without using the modular roots or the list of eligible primes from the first enumeration. Test divisibility and the same square bound directly.

The two sets of `(d,p)` candidates are asserted equal. For each pair, set `q=A/d` and test both integers `d+Bq` and `q+Bd` with `math.isqrt`. None passes both square tests; in the recorded run neither individual expression was a square in any candidate.

```text
Small primes d tested:                 91
Primes d admitting modular roots:      44
Largest R_d over all 91 primes:        1488024, at d=83,m=1
Largest R_d with modular roots:        1348056, at d=79,m=1
Independent odd-parameter scan tests:  8398371
Distinct candidate pairs:             58110
Left square / right square / both:    0 / 0 / 0
```

The larger bound at `d=83` creates no candidates because its congruence has no root. All bounds and progressions are computed with exact unbounded integers, without logarithms, floating-point roots, probable-prime tests, or external data. The inequalities in Sections 1–2 show that any composite-`A` counterexample with prime parameter `p>12` would have appeared in this finite search. Hence none exists, for any prime `p>12`.

The remaining odd primes `p≤12` are `3,5,7,11`. The source factors their small `A,B` exactly, generates every divisor of `AB`, and checks all 14 unordered factor pairs:

| p | t | factorization of A | factorization of B | P(AB) |
|---:|---:|---|---|---|
| 3 | 9 | 7·23 | 163 | false |
| 5 | 15 | 449 | 11·41 | false |
| 7 | 21 | 881 | 883 | true |
| 11 | 33 | 7·311 | 2179 | false |

This explicitly includes `p=3`, where the primitive cofactor condition `p∤3` fails. These four checks complete the lower-factor theorem for every odd prime parameter.

## 4. Upper factor and converse

For `p≡3 (mod 4)`, apply the inert-divisor congruence to the divisor `S=p` of `t=3p`. Under `P(n)`, every prime divisor `ℓ|B` satisfies `ℓ²≡1 (mod 4p²)`, hence `ℓ≡±1 (mod 2p²)` and `ℓ≥2p²−1`. For every `p≥3`,

```text
(2p²−1)²−B = 2p²(2p²−11)>0.
```

A composite `B` would have a prime divisor at most `√B`, contradicting this lower bound. Thus `B` is prime as well, for every prime `p≡3 (mod 4)`.

Conversely, two prime factors `A,B` are distinct and differ by 2. The only unordered positive factor pairs of `AB` are `(1,AB)` and `(A,B)`, with respective square sums `4t⁴=(2t²)²` and `4t²=(2t)²`. This proves (1). For `p≡1 (mod 4)`, the stated result is the lower-factor implication; no unrestricted upper-factor conclusion is inferred.

## Reproduction

Run with Python 3 and no third-party packages:

```sh
python QuarticThreeTimesPrime.py
```

The recorded complete run exited 0 and printed `SUCCESS`, in 1.643 seconds on the author's machine. Assertions check the tiny cases, the small-prime count, both exact cutoff maxima, the number of modularly eligible primes, equality of the independent enumeration sets, the candidate count, and absence of a two-square survivor. Timings vary. The finite computation together with the preceding analytic bounds proves the entire infinite prime-parameter family; it is not merely a bounded experiment. No result for parameter `p=2` or general composite parameters is claimed.
