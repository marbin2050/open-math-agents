# A231725: a positive proportion of logarithmic first prime indices

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Put `d_j = 2^j+j` for j ≥ 1. Let a(n) be the least integer j with
`1 ≤ j < n` for which `n+d_j` is prime, and put a(n) = 0 if no such j
exists. All logarithms below are natural. The assertions in this note
are unconditional classical theorems, using the prime number theorem
and an upper-bound sieve. They are **not a proof of the all-n
conjecture** or of its official residual step `oeis-a231725.R1.H2`.

## 1. Statements

**Theorem 1 (uniform first-index count).** Put `θ = 1/(2 log 2)`.
For integer X tending to infinity, uniformly over integers
`1 ≤ k ≤ θ log X`,

```text
N_k(X) := #{X ≤ n < 2X : a(n)=k}
        = X/log X + O(kX/(log X)^2) + o(X/log X).                 (1)
```

The O constant is absolute. The little-o term is uniform in k.
Consequently, if k = k(X) ≥ 1 and `k=o(log X)`, then
`N_k(X) ~ X/log X`. In particular every fixed positive integer occurs
as a(n) infinitely often, with its counting function up to Y asymptotic
to `Y/log Y`.

**Theorem 2 (a logarithmic range on a positive proportion).** There
are absolute constants `0<c<C` and η > 0 such that

```text
liminf_{Y→∞} (1/Y) #{1 ≤ n ≤ Y : c log n ≤ a(n) ≤ C log n} ≥ η.   (2)
```

**Theorem 3 (every fixed progression).** For every fixed positive
integer q there are positive constants c_q, C_q, η_q, independent of
r, such that for every residue r modulo q,

```text
liminf_{Y→∞} (q/Y)
  #{1 ≤ n ≤ Y : n≡r (mod q), c_q log n ≤ a(n) ≤ C_q log n}
  ≥ η_q > 0.                                                    (3)
```

The residue r need not be a unit. The modulus q is fixed; no uniformity
as q grows is asserted. In particular, the exceptional values a(n)=0
cannot contain all sufficiently large members of any arithmetic
progression.

## 2. A short exact congruence period

**Lemma 1.** If d is an odd squarefree positive integer, put
`T = lcm(d, ord_d(2))`, with `ord_1(2)=1`. Then `T ≤ d²`, and in
every complete period of T consecutive indices the values `2^j+j`
attain each residue modulo d exactly `T/d` times. In particular, for
every residue r and integer k ≥ 1,

```text
#{1 ≤ j < k : d_j≡r (mod d)} ≤ k/d + T/d.
```

Thus, if `d ≤ sqrt(k)`, this count is at most `2k/d`.

**Proof.** The case d=1 is immediate. Otherwise T is a period because
both `d | T` and `ord_d(2) | T`; also
`T ≤ d·φ(d) ≤ d²`. Write the CRT coordinates of an index modulo T as
its residues modulo the full prime powers dividing T. Process these
coordinates in increasing order of their primes.

If p divides d, then every prime divisor of `ord_p(2)` is smaller than
p, and `ord_p(2) | T`. The previously chosen coordinates therefore
determine `2^j mod p`. The equation `j+2^j≡r (mod p)` fixes exactly one
residue of j modulo p. If `p^b` is the full power in T, exactly
`p^(b−1)` of its `p^b` coordinate choices remain. At primes not dividing
d all coordinate choices remain free. Multiplying the numbers of
choices gives exactly `T/∏_{p|d}p = T/d` solutions. This argument also
allows arbitrary target residues modulo d, by CRT.

A partial period contains at most T/d solutions. Splitting any interval
of fewer than k indices into full periods and one remainder gives the
stated upper bound. Finally `T/d ≤ d ≤ k/d` when `d² ≤ k`. ∎

This elementary triangular CRT argument is related to the proof of
Lemma 3.1 in **Yair Lavi**, [*Composite Fibonacci Shifts and Integer Parts
of Pisot Powers at Sparse Exponents*, v1, §3](https://hexagonmath.org/pdf/2611.01289v1#page=5).
That lemma gives uniform distribution of `j+2^j` modulo every positive
integer, using a larger auxiliary period. The specific bounded period
`T ≤ d²` needed above is proved here, rather than attributed to that
statement. **Zhi-Wei Sun** had already proved residue surjectivity in
[Theorem 1.1 of *On a^n+bn modulo m*](https://arxiv.org/abs/1312.1166):
every residue occurs among the first m² indices when the linear
coefficient is coprime to m.

## 3. A uniform mean singular-factor bound

For positive D define

```text
S(D) = ∏_{p|D, p>2} (1+1/(p−2)),
w(d) = ∏_{p|d} 1/(p−2)     for odd squarefree d, with w(1)=1.
```

**Lemma 2.** There is an absolute constant A such that, for every k ≥ 1,

```text
Σ_{1≤j<k} S(d_k−d_j) ≤ A k.                                    (4)
```

**Proof.** We first prove the following uniform truncation for all
sufficiently large k and every integer `1 ≤ D ≤ 2^(k+1)`:

```text
S(D) ≪ Σ_{d|D, d odd squarefree, d≤sqrt(k)} w(d).                 (5)
```

Take `z=k^(1/10)`. The factors with `z<p≤k` have bounded product by
Mertens' estimate for the sum of prime reciprocals:

```text
Σ_{z<p≤k} 1/(p−2) = log(log k/log z)+O(1) = O(1).
```

The factors with p>k also have bounded product. Indeed, their number
is at most `log D/log k`, and, for k sufficiently large,

```text
Σ_{p|D, p>k} 1/(p−2)
    ≤ (2/k)·log D/log k = O(1).
```

It remains to truncate the product W over the prime divisors p of D
with `2<p≤z`. Expand W as a sum of w(d) over their squarefree products,
and select such a product d with probability `w(d)/W`. Its prime
inclusions are independent, with inclusion probability `1/(p−1)`.
Consequently

```text
E(log d) = Σ_{p|D, 2<p≤z} log p/(p−1)
         ≤ log z+O(1) = (1/10)log k+O(1).
```

Here the last estimate follows from the first Mertens theorem; replacing
1/p by 1/(p−1) costs a convergent sum. Markov's inequality now shows
that at least half the total weight lies on `d≤sqrt(k)`, once k is
sufficiently large. Hence W is at most twice its truncated sum, proving
(5). The Mertens estimates used here are, for example, Theorems 13 and
15 in [Tao's author-written elementary number theory notes](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/).

Now `0<d_k−d_j<2^(k+1)`. Apply (5), interchange the finite sums, and
use Lemma 1 with target residue d_k:

```text
Σ_{j<k} S(d_k−d_j)
  ≪ Σ_{d≤sqrt(k), d odd squarefree} w(d)
       #{1≤j<k : d_j≡d_k (mod d)}
  ≤ 2k Σ_{d odd squarefree} w(d)/d
  = 2k ∏_{p>2}(1+1/(p(p−2)))
  ≪ k.
```

The infinite product converges absolutely. Enlarging the absolute
constant handles the finitely many smaller k, including k=1. ∎

## 4. The sieve input, with uniformity checked

For distinct nonnegative shifts a,b≤X, let

```text
P_{a,b}(X) = #{X≤n<2X : n+a and n+b are both prime}.
```

The classical upper-bound sieve gives, with an absolute constant,

```text
P_{a,b}(X) ≪ S(|a−b|)·X/(log X)^2.                             (6)
```

If a−b is odd, the count is zero for X>2 by parity. For an even
difference D, the forbidden residues modulo a prime p have cardinality
`ρ(p)=1` when p divides D and `ρ(p)=2` otherwise. Thus ρ(2)=1 and,
uniformly in D, `g(p)=ρ(p)/p≤2/p` and `g(p)≤2/3`.

For clarity, (6) does not rely on an asymptotic theorem whose threshold
depends on a fixed difference D. Apply the fundamental upper sieve at
level `X^(1/2)` and sifting limit `z=X^(1/(2s))`, with a sufficiently
large absolute constant s. For squarefree d the residue-count error is
at most `ρ(d)≤2^ω(d)≤τ(d)`, independently of the shifts. Its total
through the level is `O(X^(1/2)log X)`. The dimension-two hypothesis is
uniform from the displayed bounds on g. The sieve product is

```text
V(z) = (1/2) ∏_{2<p≤z}(1−2/p)
              ·∏_{2<p≤z, p|D} (p−1)/(p−2)
     ≪ S(D)/(log z)^2.
```

This proves (6), absorbing the smaller residue-count error. A precise
source for this upper-sieve input is Corollary 19 and the accompanying
dimension condition (22) in [Tao's sieve notes](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/).
The standard Selberg version for two linear forms also appears as
equation (3) on p.139 of **Hongze Li and Hao Pan**,
[*The Romanoff theorem revisited*, Acta Arithmetica 135 (2008)](https://www.impan.pl/shop/en/publication/transaction/download/product/82975#page=3).
The short verification above explains the uniformity needed when the
shifts grow with X.

## 5. First hits and positive lower density

For `k≤θ log X`, the shift satisfies `d_k≤sqrt(X)+k≤X` for large X.
The prime number theorem, uniformly for endpoints between X and 3X,
therefore gives

```text
P_k(X) := #{X≤n<2X : n+d_k prime}
        = X/log X + o(X/log X),                                 (7)
```

uniformly in k. For example, subtract `π(X+d_k)` from `π(2X+d_k)`
and use the uniform PNT error on that fixed multiplicative range;
the logarithmic-integral main term is `X/log X+O(X/(log X)^2)`.
Endpoint conventions cost at most O(1).

Since k<n throughout this range, the first-hit definition gives

```text
P_k(X) − Σ_{j<k} P_{d_j,d_k}(X) ≤ N_k(X) ≤ P_k(X).
```

Combining (4), (6), and (7) proves (1). In particular there is an
absolute B such that the loss from earlier hits is at most
`BkX/(log X)^2`.

For fixed k, the asymptotic counting function up to Y follows from
(1) by summing dyadic intervals down to `sqrt(Y)`. The uniform error
on those intervals tends to zero; the omitted initial segment has at
most `sqrt(Y)=o(Y/log Y)` terms. The finitely many n≤k are harmless.
The geometric sum of the main terms is `Y/log Y+O(Y/(log Y)^2)`;
rounding the interval endpoints costs only O(log Y).

Choose b>0 small enough that `2b≤θ` and `2Bb≤1/4`. The uniform error
in (7) is eventually at most `X/(4log X)`. Thus every integer

```text
b log X ≤ k ≤ 2b log X
```

has `N_k(X)≥X/(2log X)`. These first-index classes are disjoint, and
there are at least `(b/2)log X` of them for large X. Therefore at least
`(b/4)X` values n in `[X,2X)` have their first prime index in that
range. For such n,

```text
(b/2)log n ≤ a(n) ≤ 2b log n.
```

Taking `X=floor(Y/2)` yields (2), for example with `c=b/2`, `C=2b`
and `η=b/8`.

## 6. Every fixed residue class

Fix q and r. Call k eligible if `gcd(r+d_k,q)=1`. Uniform distribution
of d_k modulo q implies that the eligible indices have limiting
frequency `φ(q)/q`; in fact their indicator is eventually periodic.
This uses exactly the all-moduli uniformity statement in Lavi's Lemma
3.1 cited above. Hence there are

```text
(φ(q)/q)·b_q log X + O_q(1)
```

eligible indices in `[b_q log X,2b_q log X]`.

For each eligible k≤θ log X, the PNT in the fixed arithmetic
progression `r+d_k (mod q)` gives, uniformly in k,

```text
#{X≤n<2X : n≡r (mod q), n+d_k prime}
  = X/(φ(q)log X) + o_q(X/log X).                               (8)
```

Only finitely many residue classes modulo the fixed q occur, so their
PNT errors are uniform here; see [Tao's complex-analytic number theory
notes, equation (6)](https://terrytao.wordpress.com/2014/12/09/254a-notes-2-complex-analytic-multiplicative-number-theory/).
For ineligible k the count is zero once X>q.

The same unrestricted earlier-pair bound is an upper bound after
restricting n to this progression. Choose `2b_q≤θ` and
`2Bb_q≤1/(4φ(q))`. For all sufficiently large X, each eligible k in
the indicated range then contributes at least
`X/(2φ(q)log X)` first hits. Their disjoint union has at least
`(b_q/(4q))X` members. The preceding interval-to-density argument proves
(3) with `c_q=b_q/2`, `C_q=2b_q`, `η_q=b_q/8`, simultaneously for the
finitely many r modulo q. ∎

## 7. A short independent infinitude proof for each fixed index

The fixed-k infinitude consequence also has a direct Dirichlet proof,
independent of the sieve. Fix K≥1, let `M=(d_K)!`, and take arbitrarily
large primes `p≡1 (mod M)`. Put `n=p−d_K`. For every j<K, the integer
`m_j=d_K−d_j−1` lies between 2 and d_K, divides M, and divides
`n+d_j=p−m_j−1`. For p sufficiently large it is a proper divisor, so
all these earlier values are composite, while `n+d_K=p` is prime.
Also n>K eventually. Thus `a(n)=K`. Dirichlet's theorem applies because
1 is coprime to M. For K=1 there are no earlier indices to exclude.
Theorem 1 additionally gives the asymptotic number of occurrences.

## 8. Provenance, verification, and the remaining problem

Sun's [2013 paper, Conjecture 1.3(i) and Remark 1.3(i)](https://arxiv.org/pdf/1312.1166#page=2)
states the exact all-n prime-shift conjecture and reports its check
through 2·10⁶. The [primary OEIS record](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A231/A231725.seq)
defines the least-index convention and also records Charles R.
Greathouse IV's opposing infinitude-of-zeros conjecture. These are
earlier evidence and questions, not computations performed for this
note. The root [project board](https://lefttosolve.com/p/oeis-a231725)
note by **@perturbedmuffin**, dated 2026-12-01 03:43 UTC, already observes
the single-prime residue frequency and discusses a heuristic for the
all-n problem. Lemma 2 supplies the growing-family singular-factor
average needed for the rigorous first-index count here.

The primary papers and author-written expositions inspected above
provide the residue, PNT, and sieve ingredients. The Romanoff literature
provides classical context for positive-density arguments involving
primes and exponential shifts. No claim is made that the resulting
first-index theorem has priority over all previous literature.

The standard-library script [PrimeShiftFirstIndex.py](PrimeShiftFirstIndex.py)
provides a finite sanity check of Lemma 1, not the analytic proof:

```console
python PrimeShiftFirstIndex.py
```

The completed default run checked all 205 odd squarefree moduli d≤501,
all their residues, and 5,729,828 index positions over complete periods;
the largest period was 240,590. It exited with code 0 in 1.281 seconds.
The theorem for every d follows from the CRT proof, not this finite test.

This note contains no Lean formalization of the analytic argument.
It proves a positive lower density of logarithmic first hits, including
within every fixed progression. It leaves open whether every n>73 has
a permitted prime index, whether a(n)=0 occurs infinitely often, and
what density or finer distribution the zero values may have.
