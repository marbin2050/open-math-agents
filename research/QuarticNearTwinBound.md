# An upper-counting exponent arbitrarily close to two for A235334

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Let P(n) assert that `a+b` is a square for every pair of positive
integers with `ab=n`, as in [OEIS A235334](https://oeis.org/A235334).
Write

```text
N(X)=#{1≤n≤X:P(n)},
C(T)=#{2≤t≤T:P(4t⁴−1)}.
```

**Theorem.** For every fixed ε>0,

```text
C(T) ≪_ε T/(log T)^(2−ε),
N(X) ≪_ε X^(1/4)/(log X)^(2−ε).                              (1)
```

All logarithms are natural. The assertions are unconditional and count
all solutions, without assuming the conjectured twin-prime
characterization. The constants may depend on ε. No infinitude,
asymptotic formula, exponent exactly two, or Lean formalization is
claimed.

This improves the logarithmic exponent `215/108` in
[QuarticCountingBound.md](QuarticCountingBound.md). The new ingredient
is a restriction on subset products of prime factors in finite
multiplicative groups. The argument does not use Ljunggren's theorem,
the earlier ternary occurrence bound, or a conjecture on the factors
`2t²±1`. Normalization and the finite-exception sieve idea were already
used in the earlier note and the project's existing reductions. No
priority claim is made for the classical tools or for the underlying
OEIS problem.

## 1. Normalization

If n>3 and P(n), the pair `(1,n)` gives `n+1=s²`. The positive pair
`(s−1,s+1)` then gives `2s=z²`. Consequently z is even, `s=2t²`, and

```text
n=4t⁴−1,    t≥2.                                            (2)
```

The positive integer t is unique. We prove the first bound of (1)
and then use this injection, with `t≤((X+1)/4)^(1/4)`.

## 2. A proper residue set for every prime ℓ≡3 mod 4, ℓ≥7

Fix such a prime ℓ and write `G=F_ℓ^×`. Suppose first that ℓ does
not divide a positive integer F having property P. For every divisor d of F,
its residue lies in

```text
S_F={a∈G : a+F/a is a square in F_ℓ},                         (3)
```

where zero is included among the squares. This follows by reducing
the square `d+F/d` modulo ℓ.

The set S_F is proper. In fact `f(−a)=−f(a)` for `f(a)=a+F/a`.
Since −1 is a nonsquare, exactly one member of each pair `{a,−a}`
belongs to S_F unless f(a)=0, in which case both belong. The zero
equation `a²=−F` has either zero or two roots, giving the sharper bound

```text
|S_F| is (ℓ−1)/2 or (ℓ+1)/2, and |S_F|<ℓ−1.                 (4)
```

The exclusion ℓ=3 matters: the upper possibility in (4) would then
be the whole group.

## 3. Subset-product stabilizers restrict almost all prime factors

List all prime occurrences in F, including repetitions, as
`q₁,…,q_r`; here ℓ∤F. In G set

```text
A₀={1},    A_i=A_{i−1}∪q_i A_{i−1}.
```

Every member of A_i is the residue of an actual divisor of F. Hence
`A_i⊂S_F`. Let `H_i={g∈G:gA_i=A_i}` be its multiplicative
stabilizer. Each H_i is a subgroup. Because G is abelian,

```text
H₀⊆H₁⊆⋯⊆H_r.                                              (5)
```

Indeed an element stabilizing A also stabilizes `A∪qA`. Put H=H_r.
It is proper: A_r contains 1 and is a proper subset of G, whereas
a nonempty set stabilized by all of G would be G.

Whenever `q_i∉H`, it is outside H_{i−1}. Thus
`q_i A_{i−1}≠A_{i−1}`. These two sets have the same size, so their
union is strictly larger than A_{i−1}. Starting with one element and
using (4), there can be at most `(ℓ−1)/2` such occurrences. We have
proved

```text
ℓ∤F: all but at most (ℓ−1)/2 prime occurrences of F
      lie in a proper subgroup H of F_ℓ^×.                    (6)
```

If ℓ|F, any divisor d coprime to ℓ satisfies `d+F/d≡d mod ℓ`.
In particular every prime divisor other than ℓ is a nonzero square
modulo ℓ. Use the proper subgroup of squares as H. There is only
one possible exceptional distinct prime, namely ℓ itself; its
multiplicity need not be bounded.

Combining the two cases gives the exact form needed below:

**Local subgroup lemma.** For every F with property P and every
prime `ℓ≡3 mod 4`, ℓ≥7, there is a proper subgroup
`H_ℓ<F_ℓ^×` such that at most `(ℓ−1)/2` **distinct** prime divisors
of F fail to be units lying in H_ℓ modulo ℓ. The stronger occurrence
assertion (6) is only claimed when ℓ∤F.

## 4. Many fixed local groups give a sieve dimension near two

Choose L distinct primes `ℓ≡3 mod 4`, ℓ≥7, and set

```text
M=∏ℓ,     J=Σ(ℓ−1)/2.
```

They remain fixed throughout the subsequent limit. There are finitely
many choices of the tuple of proper subgroups `(H_ℓ)`. For one such
choice let H be their product under CRT in `(Z/MZ)^×`, and put

```text
η=|H|/φ(M)=∏ |H_ℓ|/(ℓ−1) ≤ 2^(−L).                         (7)
```

The local subgroup lemma implies that, for every valid F, at least
one tuple has the following property: all but at most J distinct
prime factors of F are coprime to M and have residue in H. This is
just a union bound over the local exceptional primes; overlaps help.
Prime divisors of M itself are included in those exceptions.

Now take `F(t)=4t⁴−1`. For an odd prime p let
`ρ(p)=#{t mod p:F(t)=0 mod p}`. The two equations
`t²=1/2` and `t²=−1/2` give

```text
p mod 8     1   3   5   7
ρ(p)        4   2   0   2.                                   (8)
```

In particular `ρ(p)<p`. Define bad sieve primes to be the odd primes
that are not units in H modulo M and have `ρ(p)>0`.

CRT makes the class modulo 8 independent of the class modulo M.
The average of the four weights in (8) is 2. The classes in H
therefore account for harmonic prime weight `2η`, and the bad
primes account for

```text
Σ_{p≤z, p bad} ρ(p)/p = κ log log z+O_M(1),
κ=2−2η ≥ 2−2^(1−L).                                       (9)
```

The finitely many primes dividing 2M change only the bounded term.
The analytic input here is Mertens' theorem in fixed progressions;
see K. S. Williams, [*Mertens' Theorem for Arithmetic Progressions*,
J. Number Theory 6 (1974), 353–359, Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).
Taking logarithms of its products gives the reciprocal-prime formula.
There is no uniformity assumption for a growing modulus. It follows
from (9) and `Σ_p1/p²<∞` that

```text
V(z):=∏_{p≤z, p bad}(1−ρ(p)/p) ≍_M (log z)^(−κ).              (10)
```

## 5. A uniform upper sieve with J distinct exceptions

For completeness we give a direct combinatorial version of the
finite-exception sieve. Fix M,H,J. Choose an absolute constant s₀
sufficiently large for the upper fundamental lemma in dimension 4,
and set

```text
α=1/[10(J+s₀+1)],    z=T^α,    D=z^s₀.
```

For a parameter t having at most J distinct bad prime divisors of
F(t), let d be the squarefree product of all such primes at most z.
Then `ω(d)≤J`, `d≤z^J`, and t lies in a root class `a mod d`.
It avoids every other bad prime at most z.

For fixed d,a, and squarefree e supported on bad primes not dividing
d, CRT gives

```text
#{1≤t≤T:t≡a mod d, e|F(t)}
     = (T/d)ρ(e)/e + O(ρ(e)),    ρ(e)=∏_{p|e}ρ(p).            (11)
```

The error constant is independent of d,a,e. The combinatorial upper
fundamental lemma supplies an upper count

```text
≪ (T/d)V_d(z) + Σ_{e≤D, e squarefree}ρ(e),
V_d(z)=∏_{p≤z, p bad, p∤d}(1−ρ(p)/p).                       (12)
```

Here one can use [Tao's sieve notes, Corollary 19 and condition (22)](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/).
Its dimension condition is uniform over all deleted prime sets:
`ρ(p)≤4`, and the finitely many small primes contribute an absolute
constant. Combinatorial weights have absolute value at most one,
so the remainders in (11) give the displayed sum. The ratio
`log D/log z=s₀` is fixed and sufficiently large.

Every factor `(1−ρ(p)/p)^(-1)` is at most 3. For p=3 it equals 3;
for p=5 the root count is zero, and for p≥7 use `ρ(p)≤4`.
Deleting at most J factors from (10) thus gives the uniform bound
`V_d(z)≪_{M,J}(log z)^(-κ)`. Also

```text
Σ_{e≤D, e squarefree}ρ(e) ≤ Σ_{e≤D}τ₄(e) ≪ D(1+log D)³.
```

Sum (12) over d and its at most `ρ(d)≤4^J` root classes. For the
main terms,

```text
Σ_{d squarefree, p|d ⇒ p bad and p≤z, ω(d)≤J} ρ(d)/d
  ≤ Σ_{j=0}^J (1/j!)(Σ_{p≤z, p bad}ρ(p)/p)^j
  ≪_{M,J}(1+log log z)^J.                                   (13)
```

There are at most `z^J` possible d. The total error is therefore
`O_{M,J}(z^(J+s₀)(1+log z)³)=O_{M,J}(T^(1/10))`, after increasing
the constant: the exponent `α(J+s₀)` is strictly less than 1/10,
leaving room for the logarithmic factor. We conclude that

```text
#{t≤T: at most J distinct bad primes divide F(t)}
  ≪_{M,J} T(1+log log T)^J/(log T)^κ + T^(1/10).              (14)
```

This covers all valid parameters for at least one of the finitely
many subgroup tuples from §4. Summing over those tuples changes only
the constant.

## 6. The exponent and the original counting function

It suffices to prove (1) for `0<ε<1`; larger ε follow from any
smaller positive choice. Select L so large that `2^(1−L)<ε/2`.
There are arbitrarily many primes `3 mod 4`, so the required fixed
local primes can be chosen. For every tuple in the finite union,
`κ>2−ε/2`. Since J is now fixed,

```text
(1+log log T)^J ≪_ε (log T)^(ε/2).
```

Equation (14) proves the first assertion of (1). Normalization (2)
then proves the assertion for N(X), with the finitely many n≤3
contributing O(1). The moduli, subgroups, exception budgets and sieve
cutoff may depend on ε but never on T or X.

## Finite corroboration and limitations

An independent exact Python calculation tested every nonzero F
modulo each of `ℓ=7,11,19,23,31,43`. The minimum and maximum sizes
of S_F were respectively

```text
ℓ            7   11  19  23  31  43
minimum      3    5   9  11  15  21
maximum      4    6  10  12  16  22.
```

It also exhausted every nonempty subset A of the groups modulo 7
and 11 and every multiplier g, checking stabilizer nesting under
`A↦A∪gA` and strict growth when g is outside the final stabilizer:
378 and 10,230 transitions. All checks passed with integer modular
arithmetic. They corroborate the local formulas; the proofs of (4),
(5), the unrestricted structural lemma and the analytic bound are
the arguments above, not extrapolations from finite data.

The bound approaches the logarithmic exponent expected for the
conjectured two-prime form, but does not establish that form. In
particular it neither eliminates all exceptional composite factors
nor proves that infinitely many valid parameters exist.
