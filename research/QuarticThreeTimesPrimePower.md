# Prime factors in A235334 when t=3p^e

Let `P(n)` assert that `a+b` is a square for every pair of positive integers with `ab=n`. Let `p` be an odd prime and `e≥1`, and put

```text
S=p^e,   t=3S,   A=18p^(2e)−1,   B=18p^(2e)+1,
n=AB=324p^(4e)−1.
```

**Theorem.** For every odd prime `p` and every `e≥1`, the property `P(n)` implies that `A` is prime. For all primes `p≡3 (mod 4)` and all `e≥1`, we have the exact equivalence

```text
P(324p^(4e)−1) ⇔ 18p^(2e)−1 and 18p^(2e)+1 are prime.    (1)
```

Both parameters vary independently, without a cutoff in this statement. This does not assert infinitely many parameters with two prime factors, primality of `B` under `P` for `p≡1 (mod 4)`, or the conjecture for unrestricted [A235334](https://oeis.org/A235334). Parameter `p=2` and exponent zero are outside the statement. Every member has `3|t`, so this is a transverse family inside the remaining ternary branch.

The proof combines the [uniform odd-prime cofactor theorem](QuarticOddPrimeCofactor.md), the frozen [odd-parameter unit-branch certificate](QuarticThreeTimesPrime.py), and the root-profile exhaustion given here. The case `p=3` is the established [pure-three theorem](QuarticPureThree.md), also [Lean checked](QuarticPureThreeComplete.lean), with exponent `e+1`. The upper-factor implication is the existing [inert-norm result](QuarticInertUpper.lean). This extension is a written/computational proof, not a Lean formalization or an upstream checker verdict. No priority claim is made.

## 1. The unit branch is already excluded for every exponent

It remains to consider `p≥5`, so `p∤3`. If `S≤12`, the only possibilities are `S=5,7,11`, and the small cases in [QuarticThreeTimesPrime.py](QuarticThreeTimesPrime.py) check every factor pair explicitly. Suppose henceforth `S>12` and that `P(n)` holds but `A` is composite. Take the least prime divisor `d`, and write `A=dq`, where `q≥d`.

As in the uniform proof, equality `q=d` is impossible: the factor pair `(d,dB)` would give a square `z²=2d(t²+1)`, forcing `d|t²+1` and `d|3`, hence `d=3,t²=5`. Thus `q>d`, and there are positive even `x>y` satisfying

```text
x²=d+Bq,   y²=q+Bd,   d²≤A,
dx²=d²−1+4t⁴,
dy²=d²−1+2t²(d²+1),
(x−y)(x+y)=2t²(q−d).                                     (2)
```

If `p∤d²−1`, both roots are p-adic units. One of `x−y,x+y` is a unit and the other is divisible by `S²`; evenness gives `C=2S²m` for one factor and a positive integer `m`. The identical estimates used in the exponent-one proof give

```text
d≤486,   1≤m≤26,
0<|m²d−81|≤1296d²/t,
S≤R_d:=max_{1≤m≤26} floor(432d²/|m²d−81|).                (3)
```

Crucially, the frozen verifier enumerates **all odd integer values** of its parameter, not only primes. Renaming that parameter `S`, it already checks every `(d,S)` satisfying (3), `d|18S²−1`, and `d²≤18S²−1`, with `S≥13`. Its two independent enumerations agree on 58,110 pairs; neither square in (2) occurs in any of them. Thus the unit branch is excluded for every exponent. This reuse does not assume that `q−d` is a unit modulo `p`.

## 2. Every remaining least factor has a bounded root profile

In the remaining branch `p|d²−1`, choose `σ∈{−1,1}` with `d≡σ (mod p)`. Since `S>12`, we have `d<6S<S²/2`, and therefore `0<d−σ<S²`. The uniform proof gives

```text
νₚ(d−σ)=2a,   1≤a<e,
d=c p^(2a)+σ,   c even,   2≤c≤486,   p∤c.                (4)
```

It also gives both square equations (2). All these conditions are necessary for the actual least prime divisor; squarefreeness is not assumed.

We may further restrict

```text
1≤a≤floor(e/2).                                         (5)
```

Indeed, if `2a≥e+1`, then `d≥2pS−1≥6S−1`. This contradicts `d²≤18S²−1`, because

```text
(6S−1)²−(18S²−1)=2(3S−1)²>0.
```

In particular there is no root branch at `e=1`.

## 3. Exact small-exponent bounds

For `e=2`, condition (5) forces `a=1`. The relations `c p²≡−σ` and `18p⁴≡1 (mod d)` imply

```text
d | 18−c².
```

This norm is nonzero, since `c` is even and `ν₂(18)=1`. Thus

```text
c p²−1≤|18−c²|≤max(18,c²),
p²≤max(19/c,c+1/c)≤486+1/2<23².
```

It suffices to check primes `p≤22`.

For `e=3`, again (5) gives `a=1`. Cubing `c p²≡−σ` and using `18p⁶≡1 (mod d)` gives

```text
d | −18σ−c³.
```

This norm is nonzero by the same 2-adic parity observation. Therefore

```text
c p²−1≤c³+18,
p²≤c²+19/c≤486²+19/2<487².
```

It suffices to check primes `p≤486`. These bounds do not use logarithmic rounding or prime-factor tables.

## 4. A finite range for all higher exponents

For `u=3`, the uniform theorem excludes a composite lower factor whenever `t>2³¹·3³²`. Equivalently, every remaining case with `e≥4` satisfies

```text
p^e=S≤6³¹=1326443518324400147398656.                       (6)
```

Thus `p≤floor((6³¹)^(1/4))=1073179`. Also `5³⁴≤6³¹<5³⁵`, so only exponents through 34 occur for `p≥5`. All larger exponents and bases are covered by the analytic theorem, not by an unchecked extrapolation from the finite search.

The standalone [QuarticThreeTimesPrimePower.py](QuarticThreeTimesPrimePower.py) first replays the frozen unit-branch verifier. It then generates every prime base through 1,073,179 with an ordinary exact Eratosthenes sieve. It uses the two separate small-exponent bounds above, and exact multiplication/comparison for (6) at `e≥4`.

For each retained `(p,e)`, set `H=floor√A`. The program tests every profile

```text
1≤a≤floor(e/2),
2≤c≤min(486,floor((H+1)/p^(2a))),   c even,   p∤c,
σ∈{−1,1},   d=c p^(2a)+σ≤H.                              (7)
```

The `H+1` bound includes both signs. The program deliberately allows `d` to be composite and not least; including these extra divisors preserves exhaustiveness. If `d|A`, it computes `q=A/d` and tests the two integers in (2) with exact `math.isqrt`. A complete successful run gives:

| e | Base/exponent cases | Root-profile tests | Divisors of A found | Both squares |
|---|---:|---:|---:|---:|
| 2 | 6 | 24 | 0 | 0 |
| 3 | 90 | 36,682 | 0 | 0 |
| 4 | 83,771 | 41,046,734 | 0 | 0 |
| 5 | 6,653 | 6,459,146 | 0 | 0 |
| 6 | 1,280 | 1,247,712 | 0 | 0 |
| 7–34 | 874 | 1,553,346 | 12 | 0 |
| **Total** | **92,674** | **50,343,644** | **12** | **0** |

The source prints the individual exponent totals and all 12 divisibility hits, so each surviving integer-square exclusion can be independently regenerated without factoring any large number. No candidate divisor is subjected to probable-prime testing. The enumeration covers every hypothetical least factor in (4), and no candidate satisfies both required square equations. This closes the lower-factor proof for `p≥5`; the pure-three theorem covers `p=3`.

## 5. Upper factor and equivalence

For `p≡3 (mod 4)`, the inert-divisor congruence with `S=p^e` gives, under `P(n)`, `ℓ²≡1 (mod 4S²)` for every prime `ℓ|B`. Since `p` is odd, this implies `ℓ≡±1 (mod 2S²)` and `ℓ≥2S²−1`. But `S≥3` and

```text
(2S²−1)²−B=2S²(2S²−11)>0.
```

Consequently `B` cannot have a prime divisor at most `√B` and must be prime. Conversely, if `A,B` are prime, the only unordered positive factor pairs of `AB` are `(1,AB)` and `(A,B)`. Their sums are `(2t²)²` and `(2t)²`. This proves (1) on the entire two-parameter domain.

## Reproduction and precise scope

Place the two Python sources in the same directory and run:

```sh
python QuarticThreeTimesPrimePower.py
```

The script uses only the Python standard library and exact unbounded integers. It replays the independent odd-parameter enumerations and tiny cases, then performs the root-profile exhaustion. The final complete run exited 0 and printed `SUCCESS_ALL_PRIME_POWERS` in 29.302 seconds, including the unit-branch replay; timings vary. Assertions check the exact fourth-root boundary, maximal exponent, aggregate counts, small-exponent counts, and absence of any two-square survivor. The analytic estimates and the finite exclusion together prove the entire stated family. The finite run alone does not establish a universal assertion beyond its proved cutoff. No result for general composite `S`, parameter `p=2`, or the whole catalog conjecture is inferred.
