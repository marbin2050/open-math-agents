# A231725: three separated first prime hits on a positive proportion

Contributed by GitHub account **marbin2050**, with assistance from Codex.

For j≥1 put `d_j=2^j+j`. A successful index for n is an integer j with
`1≤j<n` and `n+d_j` prime. When there are at least three successful
indices, denote the first three by `b₁(n)<b₂(n)<b₃(n)`. Thus b₁ is
the positive value a(n) in [OEIS A231725](https://oeis.org/A231725).
All logarithms without a subscript are natural.

**Theorem.** There are absolute constants c>0 and η>0 such that the set
of integers n having at least three successful indices and satisfying

```text
c log n ≤ b₁(n),
b₂(n)−b₁(n) ≥ c log n,
b₃(n)−b₂(n) ≥ c log n,
b₃(n) ≤ (3/(2 log 2)) log n                                  (1)
```

has lower natural density at least η. In particular, a positive lower
density of n have three distinct permitted prime-producing indices.
The assertion concerns the actual first three successful indices,
including the exclusion of earlier hits.

This is a classical analytic proof. Its additional prime-distribution
input is Ingham's unconditional short-interval prime number theorem.
It strengthens the one-hit density result in
[PrimeShiftFirstIndex.md](PrimeShiftFirstIndex.md), whose frozen source
is unchanged. It does not settle the all-n conjecture or the official
step `oeis-a231725.R1.H2`.

## 1. The short-interval input and its uniform application

In **A. E. Ingham**, [*On the difference between consecutive primes*,
Quarterly Journal of Mathematics 8 (1937), 255–266](https://doi.org/10.1093/qmath/os-8.1.255)
([scan](https://www.dustri.org/b/files/On_the_difference_between_consecutive_primes_-_A.E.Ingham.pdf)),
Theorem 4 on p.263 establishes the asymptotic formula (1) on p.255.
The unconditional Hardy–Littlewood specialization on p.256 permits
every fixed exponent θ>5/8. In particular,

```text
π(y+y^(16/25))−π(y) ~ y^(16/25)/log y.                         (2)
```

We use the asymptotic count, not merely the existence of a prime or
a bound on consecutive-prime gaps. The sharper Huxley exponent is
unnecessary here.

The following consequence records the needed uniformity explicitly:

```text
π(y+X)−π(y) = (1+o(1)) X/log y,
uniformly for X≤y≤2X^(3/2), as X→∞.                           (3)
```

To prove it from (2), partition `(y,y+X]` into successive complete
intervals `(t,t+t^(16/25)]` and one final shorter interval. Every start
t tends to infinity uniformly, so the relative error in (2) is
uniformly o(1) over all these intervals. Also `y≤t≤y+X≤2y`, whence
`log t=log y+O(1)` uniformly. The sum of their main terms is therefore
their total length divided by log y, with relative error o(1).

The last remainder has length at most

```text
(y+X)^(16/25) ≪ X^(24/25) = o(X).
```

Its prime count is bounded by the count in one more complete interval
of the same kind, hence is `o(X/log y)` by (2). This proves (3).
The starts and endpoints are real numbers; changing conventions at
integer endpoints costs at most O(1) in the final prime count.

Write

```text
K = floor(log₂ X),       H = floor((3/2)log₂ X),
P_j(X) = #{X≤n<2X : n+d_j prime}.
```

For all j≤H, the left endpoint `y=X+d_j` lies between X and
`2X^(3/2)` for large X. Thus (3) gives

```text
P_j(X) = (1+o(1)) X/log(X+d_j), uniformly for 1≤j≤H.            (4)
```

In particular, shifts larger than X are included. No ordinary PNT
error is being subtracted across an interval much shorter than its
location.

## 2. A singular-factor bound on every sufficiently long index block

For positive D define

```text
S(D) = ∏_{p|D, p>2}(1+1/(p−2)),
w(d) = ∏_{p|d}1/(p−2) for odd squarefree d;    w(1)=1.
```

**Block lemma.** There is an absolute constant A such that whenever
`1≤L≤k` and `k≤L²`, and J is a contiguous block of at most L positive
indices smaller than k,

```text
Σ_{j∈J} S(d_k−d_j) ≤ A L.                                    (5)
```

Taking L=k gives the full preceding-row bound
`Σ_{1≤j<k}S(d_k−d_j)≤Ak`.

**Proof.** First recall an exact congruence fact. For odd squarefree
d, the period `T=lcm(d,ord_d(2))≤d²` contains exactly T/d indices in
each fiber of `j↦2^j+j (mod d)`. To see this, choose the prime-power
CRT coordinates of an index modulo T in increasing prime order.
For p|d, all prime factors of `ord_p(2)` are smaller than p. Previously
chosen coordinates therefore determine `2^j mod p`; the desired
output fixes exactly one residue of j modulo p. This retains a
fraction 1/p of the choices in that CRT coordinate. Other coordinates
are unrestricted. Multiplication gives T/d. The case d=1 is immediate.

Consequently, for `d≤sqrt(L)` and every residue r,

```text
#{j∈J : d_j≡r (mod d)} ≤ L/d+T/d ≤ 2L/d.                     (6)
```

This applies to a block at any starting index, not just an initial
segment.

For a difference `D=d_k−d_j`, we have `1≤D<2^(k+1)`. Split its prime
factors at `z=L^(1/10)` and at k. By Mertens' estimates and k≤L²,

```text
Σ_{z<p≤k} 1/(p−2) ≤ log(log k/log z)+O(1) ≤ log 20+O(1).
```

For the larger prime factors,

```text
Σ_{p|D, p>k} 1/(p−2) ≤ (2/k)·log D/log k = O(1).
```

Both corresponding products are therefore bounded by absolute
constants. These statements are for large L; the remaining finitely
many pairs `1≤L≤k≤L²` are absorbed into the final constant.

Expand the product W over `2<p≤z` dividing D. Regard a squarefree
product d of these primes as selected with probability w(d)/W. The
inclusion probability for p is `1/(p−1)`, so

```text
E(log d) ≤ Σ_{2<p≤z} log p/(p−1)
         = (1/10)log L+O(1).
```

Markov's inequality puts at least half the total weight on
`d≤sqrt(L)`, for large L. We obtain the uniform truncation

```text
S(D) ≪ Σ_{d|D, d odd squarefree, d≤sqrt(L)} w(d).               (7)
```

Sum (7) over j∈J and use (6), with target residue d_k:

```text
Σ_{j∈J}S(d_k−d_j)
  ≪ 2L Σ_{d odd squarefree} w(d)/d
  = 2L ∏_{p>2}(1+1/(p(p−2))) ≪ L.
```

The last product converges absolutely. This proves (5). The Mertens
estimates are the first and second Mertens theorems; an author-written
source is [Tao's elementary number theory notes, Theorems 13 and 15](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/).
The short-period argument and the L=k truncation were used in the
earlier first-index note; (5) is the extension to moving blocks. ∎

## 3. The pair sieve allows these larger shifts

For arbitrary distinct nonnegative shifts a,b, the uniform upper sieve
gives

```text
#{X≤n<2X : n+a and n+b prime}
  ≤ B S(|a−b|) X/(log X)^2                                   (8)
```

with an absolute constant B, once X is sufficiently large.
The argument in §4 of the earlier note also proves this statement
without an upper bound on a or b. For an odd difference there are no
pairs when X>2. For an even difference D, the forbidden-residue counts
are `ρ(p)=1` if p|D and 2 otherwise, with ρ(2)=1. Thus
`g(p)=ρ(p)/p≤2/p` and `g(p)≤2/3` uniformly. Every squarefree-modulus
remainder is bounded by `ρ(d)≤τ(d)`, independently of the shifts.

Apply the fundamental upper sieve at level `X^(1/2)` and a fixed
small-power sifting limit z. Its total remainder is
`O(X^(1/2)log X)`. The sieve product is

```text
(1/2)∏_{2<p≤z}(1−2/p)
     ·∏_{2<p≤z,p|D}(p−1)/(p−2) ≪ S(D)/(log z)^2.
```

This proves (8). Prime values under consideration exceed X, so they
survive this sifting even when the shifts exceed X. The applicable
general upper sieve and its uniform dimension condition are Corollary
19 and condition (22) in [Tao's sieve notes](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/).

## 4. Mean greater than two and bounded second moment

Take integer X and choose n uniformly from the X integers `[X,2X)`.
Let `I_j(n)` indicate primality of n+d_j, and put

```text
Z_X(n) = Σ_{j=1}^H I_j(n).
```

All j≤H are less than n for large X, so they are permitted indices.
By (4),

```text
E Z_X = (1+o(1)) Σ_{j=1}^H 1/log(X+d_j).
```

For j≤K the logarithm is `log X+O(1)`. For K<j≤H it is
`j log 2+O(1)`, since 2^j>X. Summing the resulting reciprocal-log
errors gives O(1/log X). More explicitly, the sum is

```text
K/log X + (1/log 2)Σ_{K<j≤H}1/j + O(1/log X).
```

The harmonic sum tends to log(3/2). Consequently

```text
E Z_X → μ = [1+log(3/2)]/log 2
          = 2.027657541610119… > 2.                            (9)
```

The strict inequality needs no numerical assumption: it is equivalent
to e>8/3, which follows from the positive exponential series beyond
`1+1+1/2+1/6=8/3`.

By (8) and the L=k case of (5),

```text
E Z_X² = E Z_X + 2Σ_{j<k≤H} E(I_j I_k)
       ≤ O(1) + (2AB/(log X)^2) Σ_{k≤H} k = O(1).             (10)
```

Choose an absolute M>0 bounding (10) for every sufficiently large X,
and put `γ=μ−2>0`. For such X, `E Z_X≥2+γ/2`. Since
`E(Z_X; Z_X≤2)≤2`, Cauchy–Schwarz gives

```text
γ/2 ≤ E(Z_X; Z_X≥3)
    ≤ sqrt(E Z_X² · Pr(Z_X≥3)).
```

Hence

```text
Pr(Z_X≥3) ≥ β := γ²/(4M) > 0.                                (11)
```

This already proves positive lower density of n with at least three
successful indices. The following deletions yield the stronger claim
about the first three.

## 5. Removing early and close hits

Fix a sufficiently small absolute δ>0, to be chosen after β, A and B,
and let `L=floor(δ log X)`. For large X, `L≥1`, `L≤H`, and `L²≥H`.

The number of n with any hit j≤L is, by (4), at most

```text
Σ_{j≤L} P_j(X) ≤ 2LX/log X ≤ 2δX.                            (12)
```

Consider next any successful pair j<k≤H with `k−j≤L`. If k≤L,
the L=k case of (5) bounds its entire preceding singular-factor sum
by Ak≤AL. If k>L, use (5) on the last L indices before k; its
hypothesis `k≤L²` holds because k≤H≤L². Thus (8) and a union bound
show that the number of n admitting any such close pair is at most

```text
(B X/(log X)^2) Σ_{k≤H} A L
  ≤ C₀ δX,       where C₀ = 3AB/(2 log 2).                    (13)
```

Choose δ>0 with `δ<3/(4log 2)` and
`(2+C₀)δ≤β/2`. Among the at least βX values in (11), remove the
sets in (12) and (13). At least `(β/2)X` values remain in every
`[X,2X)` for sufficiently large X.

For each remaining n, the first three successful indices are all at
most H, none is at most L, and both consecutive gaps exceed L.
Since `L+1>δ log X` and `log n≤2log X` for X≥2, these integers
satisfy (1) with `c=δ/2`. Its upper constant is exactly as stated,
because `H≤(3/(2log 2))log X≤(3/(2log 2))log n`.

Finally set `X=floor(Y/2)`. The interval `[X,2X)` lies below Y and
its members have the fixed, n-dependent property (1). Letting Y
tend to infinity proves the claimed lower density, for example
with `η=β/4`. ∎

## 6. A two-hit version needing only the ordinary PNT

If the horizon is instead `H=floor(log₂ X)`, all shifts are at most
`X+O(log X)`. The ordinary PNT gives `E Z_X→1/log 2>1`.
The second moment remains bounded by (5) and (8). Replacing the
threshold two by one in the Cauchy–Schwarz argument proves positive
lower density of at least two hits. The same early-hit and close-pair
deletions show that their actual first two indices and their gap are
bounded below by a positive constant times log n, with the second
index at most `(1/log 2)log n`. This corollary uses no short-interval
prime theorem.

## 7. Literature and scope

The exact all-n conjecture is **Zhi-Wei Sun**, [*On a^n+bn modulo m*,
Conjecture 1.3(i)](https://arxiv.org/pdf/1312.1166#page=2).
The [primary OEIS record](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A231/A231725.seq)
specifies the least-index convention. The first-index paper linked
above documents the earlier single-prime board observation and the
residue-distribution antecedents. The present moving-block bound,
short-interval mean, and deletions supply the multiple-hit argument.

Multiplicity questions for prime–power representations have extensive
precedents. **P. Erdős**, [*On integers of the form 2^k+p and some related
problems* (1950)](https://users.renyi.hu/~p_erdos/1950-07.pdf), studies
representation multiplicities in the classical Romanoff setting.
More recently **Xiao-Hui Yan**, [*On a conjecture on Romanoff type
representations* (2026)](https://arxiv.org/abs/2610.13691), proves
positive lower density for every fixed multiplicity in certain
sumsets `p+Σ2^(k_i^r_i)`. These are relevant antecedents; no priority
claim is made for positive-density multiplicity arguments. The proof
here verifies (1) for the particular shifts `2^j+j` and the actual
first three permitted indices.

No numerical prime test, unproved prime-tuple conjecture, or
independence heuristic enters the proof. The decimal in (9) is only
an illustration; its needed strict inequality was proved exactly.
The analytic argument is not Lean formalized. No fixed-progressions
version of the three-hit theorem is asserted here. Whether every
n>73 has even one permitted hit, and whether a(n)=0 infinitely often,
remain open in this work.
