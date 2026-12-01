# Fixed-third-coordinate descent for a density-one set of A287616 inputs

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Write `Q(u,v,w)=15u²+5v²+3w²`, with the exact score and rank of the
official A287616 descent. For each positive `w≡1 mod 10`, let D_w(H)
be the pairs of positive integers u,v≤H satisfying

```text
u,v odd,   v≡5 (mod 6),   u≡v (mod 4),   v≤3u,
gcd(u,v,w)=1.                                                (1)
```

Each pair is an actual input to
`OeisA287616.conjecture.R1.H2.R1.H2.R1.H1`, with
`n=(Q(u,v,w)−23)/120` a nonnegative integer. A pair is a **fixed-w
sink** if there is no nonnegative integral competitor `(x,y,w)` of
the same norm, with `gcd(x,y,w)=1`, having strictly smaller official
rank. Competitors are not required to satisfy (1), to be odd, or to
have good middle residue.

Let B_w(H) denote the sinks in D_w(H).

**Theorem 1 (uniform density-one descent).** There are absolute
constants C,H₀ such that, for every integer H≥H₀ and every positive
`w≡1 mod 10`,

```text
#B_w(H) ≤ C H²/√log H,
#D_w(H) ≥ H²/(64π²).                                        (2)
```

Consequently the proportion of inputs admitting a primitive strict
fixed-w rank drop is `1−O(1/√log H)`, uniformly in w. In particular
w may depend arbitrarily on H. The same conclusion holds after
restricting to v<u, or after summing over any nonempty finite set
of allowed third coordinates.

**Theorem 2 (sharp local obstruction).** Let s be a positive odd
integer, all of whose prime factors are `2 mod 3`, with `s≡1 mod 6`.
For every positive `w≡1 mod 10` with `gcd(s,w)=1`, the triple

```text
(u,v,w)=(9s,5s,w)                                            (3)
```

is a fixed-w sink in the strict off-diagonal branch. Its complete
list of nonnegative fixed-w competitors is

```text
(9s,5s,w),   (7s,11s,w),   (2s,16s,w).                        (4)
```

All three are primitive. The input is the unique rank minimum.
For example s=25^k, w=1 gives infinitely many such inputs, at
`n=(67·625^k−1)/6`, k≥0.

These are classical statements, not Lean formalizations. They concern
one strict fixed-w descent from the starting triple. They do not
assert that most norm values have a good fixed-w representation,
that repeated fixed-w descent reaches a good triple, or that the
whole H1 is solved.

## 1. Reduction to a binary norm and the exact rank

For (1), put

```text
m=(3u²+v²)/4.
```

Then `m≡1 mod 6`. Indeed odd squares give m odd, and modulo 3 the
condition `v≡5 mod 6` gives m≡1. Also `w²≡1 mod 40`, so

```text
Q(u,v,w)=20m+3w²≡23 (mod 120).                               (5)
```

Conversely the original H1 assumptions give precisely (1): the norm
equation excludes 3|v, and oddness with bad middle residue gives
`v≡5 mod 6`; the excluded repair windows then require `u≡v mod 4`
and `v≤3u`. Thus D_w(H) counts the actual input domain, not an
auxiliary variant of the problem.

For clarity, the official score is defined using

```text
odd = all three coordinates odd;
bv = 0 if odd and v≡1 mod 6, otherwise 1;
bw = 0 if odd and w≡1 mod 10, otherwise 1;
rv = 0 if odd and u≢v mod 4, otherwise bv;
rw = 0 if u+w≡0 mod 3, otherwise bw;
score = 5(bv+bw)+rv+rw+(0 if odd, otherwise 2).
```

Every input (1) has score 6. At fixed norm `M=120n+23`, the rank is

```text
score·(3M+1)+u+v+w.                                         (6)
```

All nonnegative representations of M have coordinate sum less than
`3M+1`. The original source is
`reductions/OeisA287616.conjecture.R1.H2.R1.H2.R1.lean`, git blob
`fd2050510331e68963810ff5d0de95d4b741bbbe`.

## 2. At most one H1 sink for each (m,w)

**Lemma.** For each fixed pair m,w, at most one pair satisfying (1)
can be a fixed-w sink.

Suppose two such pairs `(u,v)` and `(x,y)` are sinks. They are
primitive fixed-w competitors for each other. Hence their ranks
are equal. Both have score 6 and the same norm, so

```text
u+v=x+y=S,    3u²+v²=3x²+y²=4m.                              (7)
```

Substitution of `v=S−u`, `y=S−x` gives

```text
(u−x)(4(u+x)−2S)=0.
```

If u=x then v=y. Otherwise
`x=S/2−u=(v−u)/2`, an even integer since `u≡v mod 4`.
This contradicts x odd. Thus the two inputs coincide.

This argument includes all possible primitive fixed-w competitors
in the sink definition. It does not discard even pairs or assume
that the global rank minimum has score 6. If a smaller-score
competitor exists, the given input simply is not a sink.

## 3. Sparsity of binary norm values: a direct upper bound

Set `a=(u+v)/2`, `b=u`. Then

```text
m=a²−ab+b².                                                 (8)
```

We need the classical bound that at most `O(X/√log X)` positive
integers up to X are represented by this Eisenstein norm. Only an
upper bound is needed, and the following proof avoids invoking the
full Bernays asymptotic.

If p≡2 mod 3 divides `a²−ab+b²`, then p divides both a and b.
For p=2, check the three nonzero pairs modulo 2. For odd p, if b
is nonzero, a/b would give a nontrivial cube root of unity after
negation. This is impossible in a group of order `p−1≡1 mod 3`.
If b=0 modulo p, a=0 follows directly. Repeated division shows that
every such prime has even valuation in a represented m.

Let A(Y) count the positive integers up to Y having no prime factor
`2 mod 3`. We first establish

```text
A(Y) ≪ Y/√log Y,     Y≥2.                                   (9)
```

Sift the integers up to Y by the primes `p≡2 mod 3`. Their local
density is 1/p, with remainder O(1) for every squarefree modulus.
Take sieve level `D=Y^(1/2)` and sifting limit `z=D^(1/s₀)`, where
s₀ is a sufficiently large fixed constant. The combinatorial upper
fundamental lemma gives

```text
A(Y) ≪ Y∏_{p≤z, p≡2 mod 3}(1−1/p)+D.
```

Its dimension condition is bounded by the ordinary dimension-one
prime product, uniformly in the subset of sieving primes. The
remainder sum is O(D), since the combinatorial weights have absolute
value at most one. Mertens' theorem in the fixed progression modulo
3 gives the product `≍(log z)^(−1/2)`, proving (9).
The inputs are [Tao's upper fundamental lemma, Corollary 19 and
condition (22)](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)
and [K. S. Williams, *Mertens' Theorem for Arithmetic Progressions*,
J. Number Theory 6 (1974), Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).
The modulus is fixed; no estimate uniform in growing moduli is used.

By the even-valuation condition, each represented integer m has a
unique decomposition `m=d²a`, where d contains exactly half of each
inert-prime valuation and a has no inert prime factor. Thus their
count up to X is at most

```text
Σ_{d≤√X} A(X/d²).
```

For `d≤X^(1/4)`, (9) bounds this sum by
`O(X/√log X)Σ_d1/d²`. For the remaining d, use `A(Y)≤Y`, giving
`O(X^(3/4))`. Consequently

```text
#{m≤X:m=a²−ab+b² for some integers a,b} ≪ X/√log X.            (10)
```

Only the necessary inert-valuation condition was used. No assertion
about unique factorization or the converse norm criterion is required.
The norm-counting scale is classical, not a novelty claimed here.

For u,v≤H, one has m≤H². The uniqueness lemma and (10) therefore give the first
bound in (2), with a constant independent of w.

## 4. A uniform positive denominator and the density conclusion

For every allowed w, consider just the pairs

```text
u≡v≡5 (mod 12),    v<u≤H,    gcd(u,v)=1.                      (11)
```

They satisfy (1) for every w, since coprimality of u,v is already
enough for primitivity of the triple. These pairs number

```text
H²/(32π²)+O(H log H).                                       (12)
```

Here is the constant and its uniformity. For `(d,12)=1`, the number
of integers u≤H in the progression `u≡5 mod 12` divisible by d is
`H/(12d)+O(1)`. It is zero when d shares a prime factor with 6.
Möbius inversion therefore counts the ordered coprime pairs as

```text
(H²/144) Σ_{(d,6)=1} μ(d)/d²+O(H log H)
 = (H²/144)·(9/π²)+O(H log H).
```

There is no coprime diagonal pair in this progression, so v<u takes
exactly half. This proves (12), which implies the second bound in
(2) for sufficiently large H. Its threshold is independent of w.

Dividing the two bounds proves the asserted uniform relative
density. The same lower family (11) lies in the strict v<u branch,
so the argument also applies after that restriction. Finally both
the upper and lower bounds may be summed over any finite set of
allowed w, with the same constants. This proves Theorem 1.

## 5. A complete strict off-diagonal family of sinks

Suppose s has the properties in Theorem 2. For every odd prime
`p≡2 mod 3`, the equation `3x²+y²≡0 mod p` forces `x≡y≡0`:
apply the inert norm argument from §3 to
`a=(x+y)/2`, `b=x` in F_p. If

```text
3x²+y²=268s²,
```

successively peel off each prime occurrence of s. It follows that
`x=sX`, `y=sY`, with

```text
3X²+Y²=268.
```

The complete nonnegative solution list is

```text
(X,Y)=(2,16), (7,11), (9,5).                                 (13)
```

Indeed `0≤X≤9`; checking those ten values yields precisely (13).
This proves completeness of (4), including the even competitor.
Since w is odd and `gcd(s,w)=1`, all three triples in (4) are
primitive.

The first two odd pairs have middle coordinate `5 mod 6`, since
`s≡1 mod 6`, and their first two coordinates agree modulo 4.
Both therefore have score 6. Their coordinate sums are respectively
`14s+w` and `18s+w`. The even pair has both bad flags equal to one
and score 13 or 14, so cannot compete with the score-six input.
Thus (3) is the unique rank minimum; the odd alternative has exact
rank gap 4s.

These are genuine H1 inputs: the original norm is
`1340s²+3w²≡23 mod 120`, and v=5s<u=9s. Theorem 2 follows.
It also shows that the bound of one sink for each (m,w) is attained,
at `m=67s²`, and that density one cannot be replaced by an all-input
fixed-w descent statement. No failure of the full H1 is implied:
its successful competitor may change w.

There is an elementary uniform lower bound as well. Every allowed
w is coprime to 5, so all s=25^k are available for that w. Hence

```text
#B_w(H) ≥ 1+floor(log(H/9)/log 25),    H≥9,                   (14)
```

uniformly over `w≡1 mod 10`. No claim that this lower bound or the
upper rate in (2) is asymptotically sharp is made.

## 6. Exact checks, provenance and scope

Run the independently written, standard-library Python program with

```text
python PolygonFixedWSinks.py
```

Its default run uses H=300 and w=1,11,101,1001. It enumerates every
relevant nonnegative pair with `3x²+y²=4m`, `m≤H²`, `m≡1 mod 6`, so the minimum-rank comparison
for each input includes all its fixed-w competitors, even those
outside the input box or of even parity. The results were:

| w | Actual input pairs | Fixed-w sinks | Coprime pairs in (11) |
|---:|---:|---:|---:|
| 1 | 3100 | 693 | 284 |
| 11 | 3069 | 681 | 284 |
| 101 | 3099 | 692 | 284 |
| 1001 | 2995 | 682 | 284 |

The program checked uniqueness in each (m,w), the complete base
list (13), 66 exact scaled-family examples, and the inert norm test
at seven primes. The run ended `SUCCESS` in 0.404 seconds. Finite
checks corroborate the formulas; the asymptotic claims are proved
in §§2–4 and are not inferred from that table.

The original move calculus and score are from Cao, Guo, Qiu, Feng
and Gao, [arXiv:2606.26035v1](https://arxiv.org/abs/2606.26035v1).
Prior project notes #126074 (@yhay81), #621050 (@i-kacba), and the
u<v comparison in PR #104381 identified and analyzed portions of
the residual branch. The [diagonal classification](PolygonDescentFixedW.md)
is a separate result. Norm sparsity and the analytic tools above
are classical, with their needed specializations proved here; no
priority claim is made for those ingredients or for the base
calculation (13).

The [primitive asymptotic manuscript](PolygonPrimitiveAsymptotic.md)
proves that every sufficiently large n has a primitive good positive
triple, by a different argument. It does not hold w fixed and is not
used here. Conversely the present density-one theorem is about
starting triples in a box, not about all n, all norm values, or
termination at a good fixed-w representation. No Lean compilation
or project-checker verdict is claimed for either proof in this note.
