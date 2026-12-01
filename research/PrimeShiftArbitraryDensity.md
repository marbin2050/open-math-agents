# A231725: arbitrarily many separated early prime hits on a positive proportion

Contributed by GitHub account **marbin2050**, with assistance from Codex.

For `j≥1` put `d_j=2^j+j`. A successful index for n is an integer j
with `1≤j<n` and `n+d_j` prime. When there are at least m successful
indices, write their actual first m as `b₁(n)<⋯<b_m(n)`. Thus b₁ is
the positive value a(n) in [OEIS A231725](https://oeis.org/A231725).
All logarithms are natural.

**Theorem.** For every fixed positive integer m and every ε>0, there
are constants c>0 and η>0 such that the set of n satisfying

```text
c log n ≤ b₁(n),
b_{i+1}(n)−b_i(n) ≥ c log n       (1≤i<m),
b_m(n) ≤ ε log n                                             (1)
```

has lower natural density at least η. In particular these n have at
least m distinct permitted prime-producing indices. Both constants may
depend on m and ε; neither numerical values nor uniformity as m grows
are asserted.

This is an application of Maynard's prime-cluster method, using the
uniform rough-tuple lemma proved explicitly by Xiao-Hui Yan. The
admissible-subset averaging and high-moment argument also follow that
established method. The arithmetic work here concerns the particular
shifts `2^j+j`, and excluding earlier hits and close index pairs. No
priority claim is made for the method. The theorem strengthens the
three-hit conclusion in [PrimeShiftMultipleHits.md](PrimeShiftMultipleHits.md).
It does not prove that every n>73 has a successful index, or solve the
official residual step `oeis-a231725.R1.H2`.

## 1. The published uniform input

We use **Xiao-Hui Yan**, [*On a conjecture on Romanoff type
representations*, arXiv:2610.13691v1](https://arxiv.org/html/2610.13691v1),
**Lemma 2.4**. Its precise applicable conclusion is: for each m≥1
there are an integer k≥1 and constants ρ₀,a,X₀>0, depending only on m,
such that, for every integer X≥X₀ and every admissible k-element set
`H⊂[1,X^(1/10)]`, at least

```text
a X/(log X)^k                                                (2)
```

integers n in `[X,2X)` have at least m prime values among `n+h`, h∈H,
and all k values have no prime divisor at most `X^ρ₀`. Here admissible
means that the shifts do not occupy every residue class modulo any prime.

The lemma is uniform over H, which is essential: H will vary with X.
It is a consequence of **James Maynard**, [*Dense clusters of primes
in subsets*, Compositio Math. 152 (2016), 1517–1554](https://doi.org/10.1112/S0010437X16007296)
([primary PDF](https://compositio.nl/Content/prize2018_maynard.pdf)),
Theorem 3.1 and its proof, especially (6.2)–(6.11). A positive summand
in (6.2) has all chosen forms rough; (6.3) bounds its weight. This
retains roughness in the unweighted count, rather than obtaining it
from the theorem's prime-count conclusion alone.

For clarity, the distribution hypotheses use the whole integer set,
the ordinary primes, `B=1`, and level `θ=1/3`; k is fixed. For a
monic form `n+h` with `1≤h≤X^(1/10)`, translating the unshifted
interval changes each progression count by `O(h+1)`. Summed over
`q≤X^(1/3)`, this costs `O(X^(13/30))`; the change in the centering
term costs `O((h+1)log X)`, using `Σ_{q≤Q}1/φ(q)≪log Q`.
Thus ordinary Bombieri–Vinogradov for `[X,2X)` gives the required
progression error with any fixed logarithmic saving, uniformly in h.
Counting integers in a
residue class has error O(1), so the other two hypotheses are immediate.
The prime number theorem gives the uniform mean `~X/log X`.
One can use the ordinary endpoint theorem; no short-interval prime
number theorem or growing-modulus individual progression asymptotic is
required. See the author-written statement of Bombieri–Vinogradov in
[K. S. Kedlaya's notes, Theorem 1](https://kskedlaya.org/18.785/bombieri.pdf).

Yan's Lemma 2.4 gives exactly the constants and uniformity used in (2).
Its other results concern different offset sets, not the A231725 first
indices. The rough-count moment and averaging strategy below are
adaptations of Yan's Lemma 2.3 and §3.

## 2. Uniform mean bounds for singular factors

For C>0 and a positive integer D define

```text
F_C(D)=∏_{p|D, p>2}(1+C/p).
```

**Lemma 1.** For every fixed C>0 there is A_C such that, for all K≥2
and every k∈{1,…,K},

```text
Σ_{1≤j≤K, j≠k} F_C(|d_k−d_j|) ≤ A_C K.                      (3)
```

All constants in this section are independent of k and K.

For an odd squarefree d, the sequence `2^j+j mod d` has period
`T=lcm(d,ord_d(2))≤d²`, and each residue occurs exactly T/d times
in a complete period. Here `ord_1(2)=1`. To verify uniformity, process
the prime-power CRT coordinates of an index modulo T in increasing
prime order. For p|d, all prime factors of `ord_p(2)` are smaller
than p. The already chosen coordinates determine `2^j mod p`, and
the desired residue fixes exactly one choice of `j mod p`. This
retains a proportion 1/p at each such prime. The remaining coordinates
are free. Consequently, in any block of at most L indices,

```text
#{j : d_j≡r (mod d)} ≤ L/d+T/d ≤ 2L/d,  if d≤sqrt L.          (4)
```

The exact short-period proof, with its relation to work of Sun and
Lavi, is also given in [PrimeShiftFirstIndex.md](PrimeShiftFirstIndex.md),
§2. We need its quantitative bound, not equidistribution without a
period estimate.

To prove (3), take `z=K^β`, where `β=1/(20(C+1))`. Uniformly for
`1≤D<2^(K+1)`, the factors with `z<p≤K` have bounded product by
Mertens' estimate for the sum of prime reciprocals. The factors with
p>K do too, since

```text
Σ_{p|D, p>K} C/p ≤ (C/K) log D/log K = O_C(1).
```

For the product W over `2<p≤z` dividing D, expand into squarefree
divisors with weights `w_C(d)=C^ω(d)/d`. Under probability
`w_C(d)/W`, the inclusion probability of p is `C/(p+C)`. Thus

```text
E(log d) ≤ C Σ_{p≤z} log p/p
         ≤ Cβ log K+O_C(1) ≤ (1/20)log K+O_C(1).
```

Markov's inequality places at least half the total weight on
`d≤sqrt K`, for sufficiently large K. We obtain

```text
F_C(D) ≪_C Σ_{d|D, d odd squarefree, d≤sqrt K} C^ω(d)/d.        (5)
```

Apply (4) with L=K and target d_k, then sum (5):

```text
Σ_{j≠k} F_C(|d_k−d_j|)
  ≪_C K Σ_{d odd squarefree} C^ω(d)/d²
  = K·O_C(∏_{p>2}(1+C/p²)) ≪_C K.
```

The possible j=k may be included in the congruence count, but never
in F_C; every D used is positive. Finitely many small K are absorbed
in A_C. This proves Lemma 1.

Every fixed power of F_C has the same mean bound. Indeed, for fixed
r≥1, `(1+C/p)^r≤1+C'/p`, with C' depending only on C,r, so
`F_C(D)^r≤F_{C'}(D)`.

We will also use the moving-block form from
[PrimeShiftMultipleHits.md](PrimeShiftMultipleHits.md), §2. For
`S(D)=∏_{p|D,p>2}(1+1/(p−2))`, there is an absolute A such that

```text
Σ_{j∈J} S(d_k−d_j) ≤ A L                                    (6)
```

when `1≤L≤k≤L²` and J is a contiguous block of at most L indices
below k. Its proof is the same truncation, using `z=L^(1/10)` and
`log k/log L≤2`, followed by (4). In particular the full preceding
row is at most Ak. This precise block estimate is needed for the
successive-gap conclusion.

## 3. Every fixed moment of the rough count is bounded

Choose a fixed `0<ρ<ρ₀`. For
`K≤c₀ log X`, where c₀>0 is fixed, let

```text
R(n)=#{1≤j≤K : n+d_j has no prime divisor ≤X^ρ}.
```

**Lemma 2.** For every fixed positive integer q,

```text
Σ_{X≤n<2X} R(n)^q ≪_{q,ρ,c₀} X.                             (7)
```

We will use q=2k. The sifting limit in its proof can be chosen smaller
than the roughness threshold, so this statement holds for every fixed
q and ρ.

Here are the uniform sieve details. For t distinct chosen indices,
let ν(p) be the number of residues occupied by their shifts modulo p.
If ν(p)=p, then p≤t; for large X the count of simultaneously rough
values is zero. Otherwise `ν(p)≤min(t,p−1)`. For squarefree d the
number of n in the forbidden CRT classes is

```text
X ν(d)/d + O(ν(d)),     ν(d)=∏_{p|d}ν(p)≤t^ω(d).
```

Use the combinatorial upper sieve at level `X^(1/2)` and sifting
limit `X^σ`, where `0<σ<ρ` is sufficiently small depending only on
t and ρ. Its dimension condition is uniform: for p>2t use
`ν(p)≤t`, and the finitely many smaller primes contribute only a
t-dependent constant. Its remainder is
`O_t(X^(1/2)(log X)^(t−1))`. The relevant upper sieve is
[Tao's sieve notes, Corollary 19 and condition (22)](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/).
Choosing σ small ensures the required fixed ratio between sieve level
and sifting limit. The less restrictive sifting limit bounds the
original rough count from above and avoids endpoint conventions.

The sieve product is bounded by

```text
O_{t,ρ}((log X)^(-t)) · ∏_{a<b} F_{C_t}(|d_{j_a}−d_{j_b}|).    (8)
```

To see this, divide each local factor by `(1−1/p)^t`. If p>2t
divides no pair difference, ν(p)=t and the quotient is at most 1
by Bernoulli's inequality. Otherwise it is at most `1+C_t/p`.
Small primes contribute a bounded constant. Multiplication and
Mertens' product estimate give (8).

The sum of the product in (8) over distinct ordered t-tuples is
`O_t(K^t)`. If `E=t(t−1)/2>0`, the arithmetic-geometric mean
inequality bounds the product of its E pair factors by the average
of their E-th powers. For one selected pair, its other t−2 indices
have at most `K^(t−2)` choices, while Lemma 1 and the power bound
after it give `Σ_{i≠j}F_{C_t}(|d_i−d_j|)^E≪_t K²`.
For t=1 the assertion is immediate.

It follows that the t-th factorial moment of R, summed over n, is

```text
≪_{t,ρ} X K^t/(log X)^t
          + K^t X^(1/2)(log X)^(t−1) ≪_{t,ρ,c₀} X.             (9)
```

Expanding the fixed raw moment R^q into factorial moments proves
(7). Repeated indices are thereby included. In particular no
independence of the primality or roughness events is assumed.

## 4. Many admissible tuples yield a positive proportion

Fix m,ε, choose k,ρ₀ from (2), and then choose a fixed `0<ρ<ρ₀`.
Set

```text
c₀=min(ε/2,1/(20 log 2)),    K=floor(c₀ log X).
```

For large X, `d_K≤X^(1/10)`. Fix an index residue class modulo a
period T for `d_j` simultaneously modulo all primes p≤k, including
the parity period 2. This is a fixed integer depending only on k.
There are `K/T+O_k(1)` indices from this class in `[1,K]`.
Every k-subset of them is admissible: its shifts occupy one residue
at p≤k, and fewer than p residues when p>k. Consequently there are
`≫_k K^k` available admissible sets.

Let N(n) count those sets for which at least m chosen shifts are
prime-producing at n and all chosen values are X^ρ-rough. Uniformly
applying (2) to each set gives

```text
Σ_{X≤n<2X} N(n) ≫_m K^k X/(log X)^k ≫_{m,ε} X.               (10)
```

The multiplicities are controlled by `N(n)≤R(n)^k`. Lemma 2 gives
`Σ N(n)²≪_{m,ε}X`. Cauchy–Schwarz now implies that, for some
η₀=η₀(m,ε)>0 and every sufficiently large integer X,

```text
#{X≤n<2X : at least m successful indices lie in [1,K]} ≥ η₀ X. (11)
```

There are no restrictions on n outside those counted, and no claim
that each admissible set has m prime values simultaneously.

## 5. Removing earlier hits and short gaps

Choose a small fixed δ>0 after η₀ is known, and put
`L=floor(δ log X)`, with δ<c₀. Uniformly for j≤K the prime number
theorem gives `#{X≤n<2X:n+d_j prime}≪X/log X`. Hence at most
`O(δX)` values n have a successful index j≤L.

The uniform prime-pair upper sieve gives

```text
#{X≤n<2X : n+d_j and n+d_k prime}
  ≪ S(d_k−d_j) X/(log X)²,       j<k≤K.                        (12)
```

For an odd difference the count is zero for large X. For an even
difference the forbidden-residue counts are 1 at primes dividing
the difference and 2 otherwise, with bounded CRT remainders. This
gives (12) uniformly in the shifts, as explained in §3 of the
three-hit note from the same upper sieve cited above.

For k>L, the preceding L indices form a block to which (6) applies:
`k≤K≤L²` for all sufficiently large X. For k≤L use the full-row
bound Ak. Thus

```text
Σ_{k≤K} Σ_{max(1,k−L)≤j<k} S(d_k−d_j) ≪ K L.
```

By (12), at most `O(c₀δX)` integers n have two successful indices
in `[1,K]` whose difference is at most L. The constants here do not
depend on δ; only the sufficiently-large-X threshold does. Choose
δ small enough that both discarded sets together have size at most
`η₀X/2`. By (11), at least `η₀X/2` integers n remain in `[X,2X)`.

For every remaining n the actual first m indices are at most K,
the first exceeds L, and every consecutive gap exceeds L. Since
`L+1>δ log X`, `log n≤2 log X` for n∈[X,2X), X≥2, and
`K≤c₀ log n≤ε log n`, these are precisely (1) with `c=δ/2`.
Also K<n for all sufficiently large X, as required in the original
definition of successful indices.

Finally, for any large Y use the block with `X=floor(Y/2)`.
It lies below Y and contributes at least `η₀X/2` integers satisfying
the same fixed inequalities (1). The lower natural density is
therefore at least `η₀/4>0`. This completes the proof.

## Scope and provenance

This manuscript is a classical analytic argument, with no Lean or
computer-certified analytic claim. It uses no prime-tuples conjecture
and no independence model. The fixed-m density constants are not
computed. No extension uniform in m or in an arithmetic-progression
modulus is asserted.

The underlying framework and the roughness refinement are credited
to Maynard and Yan. The quantitative short-period arithmetic and
moving-block estimates for `2^j+j` are proved here and in the two
linked earlier notes. Earlier project work by @perturbedmuffin noted
the elementary single-prime observation; it is not the multiplicity
and localization theorem above. This result leaves the all-n
conjecture and its official H2 unresolved.
