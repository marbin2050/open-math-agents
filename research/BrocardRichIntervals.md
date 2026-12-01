# Uniform rich square intervals and a quantitative deficit budget

Write `π(x)` for the number of primes at most `x`, and use natural logarithms. For integers `2≤a<b`, put

```text
I(a,b) = {a,a+1,…,b−1},       D(a,b)=b−a,
Q(a,b) = π(b²)−π(a²).
```

The square endpoints are composite, so `Q(a,b)` counts primes strictly between them. The results below are deductions from Järviniemi's quantitative theorem, together with elementary counting and a discrete interval-covering argument. They give a positive-constant lower rate, not a prime-number-theorem asymptotic with coefficient tending to 1.

**Uniform theorem.** For every `0<ε<43/50`, let `α=7/50+ε`. There are constants `κ,C>0` and a single set `S⊂{2,3,…}`, independent of `X`, such that

```text
#(S∩[2,X]) ≤ C X^α                       for all X≥2,      (1)
```

and, simultaneously for every integer block `2≤a<b`,

```text
I(a,b) contains any m∉S  ⇒  Q(a,b) ≥ κ a(b−a)/(2 log b).  (2)
```

Thus outside the sparse set, a base belongs to no deficient block, even when both endpoints are chosen after that base. A related estimate below controls the total fractional deficit over every disjoint family of blocks. Statements with the exponent `7/50+ε` for arbitrary `ε>0` follow by using a smaller positive parameter when necessary. All constants, including `κ`, may depend on `ε`.

## The primary input and a sparse set of poor square cells

The input is Olli Järviniemi, *On large differences between consecutive primes*, arXiv:2212.10965v2, **Theorem 3.2, page 11** ([primary PDF](https://arxiv.org/pdf/2212.10965v2#page=11), [HTML](https://arxiv.org/html/2212.10965v2#S3)). In the case needed here: for each `ν>0`, there are `C₀,d₀>0` such that any disjoint collection of intervals

```text
[n,n+√n],   n an integer in [Y,2Y],
π(n+√n)−π(n) ≤ d₀√n/log Y
```

has fewer than `C₀Y^(7/100+ν)` members, for sufficiently large `Y`. This is the stated computer-assisted theorem of the preprint; its underlying computation is not replayed here.

Set `ν=ε/2` and `κ=d₀/2`. Define

```text
P(m) = π(m²+m)−π(m²),
E = {m≥2 : P(m)<κ m/log m},       E(X)=#(E∩[2,X]).
```

We have

```text
E(X) ≤ C₁ X^α                            for all X≥2.     (3)
```

Indeed, take the members with `m²∈[Y,2Y)` for dyadic `Y`. The intervals `[m²,m²+m]` are pairwise disjoint, since `m²+m<(m+1)²`. Moreover `log Y≤2 log m`, so the defining inequality for `E` implies the deficiency inequality in Theorem 3.2. There are therefore `O(Y^(7/100+ν))` such members. Summing the geometric series over `Y≤X²` gives `O(X^(7/50+2ν))`; finitely many small values are absorbed into `C₁`. Notice that the coefficient `d₀` is allowed to depend on `ν`; no uniformity beyond the source's statement is assumed.

## Every block has an explicit broken-cell bound

Each prime counted by `P(m)`, for `m∈I(a,b)`, belongs to `(a²,b²)`. These half-square cells are disjoint. Consequently, writing `e(a,b)=#(E∩I(a,b))`, we have for **every** block

```text
Q(a,b) ≥ κ Σ_{m∈I(a,b)\E} m/log m
       ≥ κ a/log b · (D(a,b)−e(a,b)).                     (4)
```

The last step uses only `m≥a`, `log m≤log b`, and positivity of both logarithms.

For any finite family of pairwise disjoint blocks `I(aⱼ,bⱼ)` with `2≤aⱼ<bⱼ≤X`, equation (4) gives the **deficit budget**

```text
Σⱼ (D(aⱼ,bⱼ) − [log bⱼ/(κ aⱼ)]Q(aⱼ,bⱼ))₊ ≤ E(X)
                                                   ≤ C₁X^α, (5)
```

where `z₊=max(0,z)`. Each summand is at most `e(aⱼ,bⱼ)`; disjointness makes their sum at most `E(X)`. In particular, for any `0<η<1`, the total length of the blocks in that family satisfying

```text
Q(aⱼ,bⱼ) < (1−η)κ aⱼD(aⱼ,bⱼ)/log bⱼ
```

is at most `η⁻¹C₁X^α`. This holds uniformly over the choice of the disjoint family. There is also a pointwise consequence for all sufficiently long blocks: if `b−a≥2C₁b^α`, then (4) gives `Q(a,b)≥κ a(b−a)/(2 log b)`, with no exceptional-endpoint condition.

## One exceptional set gives uniformity over all containing blocks

Define the set in (1) by

```text
S = ⋃ { I(a,b) : 2≤a<b and e(a,b)>(b−a)/2 }.             (6)
```

This definition is global: it has no cutoff `X`. If a block contains a point outside `S`, that block has at most half its bases in `E`. Formula (4) then gives (2). It remains to prove (1).

Because `α<1`, equation (3) implies `E(b)≤b/4` for every sufficiently large `b`. Fix sufficiently large `X`. If a block in (6) contains a base `m≤X` but has `b>2X`, then

```text
b−a ≥ b−m ≥ b−X > b/2,
e(a,b) > (b−a)/2 > b/4 ≥ E(b),
```

a contradiction. Thus all relevant blocks have `b≤2X`; there are only finitely many of them.

From this finite family, greedily select a longest remaining block and discard every block intersecting it, repeating until none remain. The selected blocks `Jᵢ=[uᵢ,uᵢ+Lᵢ)` are pairwise disjoint. Every discarded block has length at most `Lᵢ` and intersects `Jᵢ`, so it is contained in `[uᵢ−Lᵢ,uᵢ+2Lᵢ)`, an integer block of cardinality `3Lᵢ`. Hence

```text
#(S∩[2,X]) ≤ 3ΣᵢLᵢ ≤ 6Σᵢ#(E∩Jᵢ) ≤ 6E(2X).            (7)
```

Equations (3) and (7), with the finitely many small `X` absorbed into `C`, prove (1). This supplies the claimed simultaneous conclusion for arbitrary overlapping blocks, rather than only for one preselected partition.

## Consequences for consecutive prime squares

Let `p≥3` be prime, let `q` be the next prime, put `Dₚ=q−p`, and let `Bₚ` count primes in `(p²,q²)`. Bertrand gives `q<2p`, hence `log q≤2 log p`. Set `c=κ/2`. Applying (4) to the disjoint blocks `I(p,q)` gives

```text
Σ_{3≤p≤X} (Dₚ − [log p/(c p)]Bₚ)₊ ≪ε X^(7/50+ε).       (8)
```

For every fixed `0<η<1`, it follows that

```text
Σ_{3≤p≤X, Bₚ<(1−η)c pDₚ/log p} Dₚ
                                   ≪ε η⁻¹X^(7/50+ε).     (9)
```

Indeed the summand in (8) exceeds `ηDₚ` for each interval in (9). The bases counted on the right of (4) lie below `2X`, which only changes the implicit constant in (8). Also, if `p∉S`, equation (2) gives `Bₚ≥(κ/4)pDₚ/log p`. Thus (8)–(9) concern a growing prime-count threshold proportional to `p(q−p)/log p`, while (1)–(2) give simultaneous richness in every integer square block containing an unexceptional base.

For the canonical zero-based prime indexing, the conjecture starts at `p=3`, not `p=2`: `(4,9)` contains only `5,7`, whereas `(9,25)` contains `11,13,17,19,23`.

## Prior work and scope

The [public Brocard leaf board](https://lefttosolve.com/p/Brocard.brocard_conjecture.ferreira_large_n) already contains **@flash631's #826418**, which proves the same weighted exponent for the fixed threshold of fewer than four primes using Theorem 3.2. That estimate is not claimed as new here. The present extension is the quantitative deficit budget (5), its growing-threshold version (8)–(9), and the single maximal exceptional set giving the all-block uniformity (1)–(2). The identified prior work also includes **@brennanmceachran's #813219–#813354** on weighted exceptions/localized rich examples, and **@flash631's #833832** on fourth-successor, pointwise prime-gap, and sieve reductions. No claim is made to an exhaustive priority survey.

This is a written deduction from the cited primary theorem, not a new verification of its computer-assisted sieve, a Lean formalization, or a certified finite-range extension. No finite global prime-gap table is used. Sparse exceptional sets can still be infinite, so neither the universal Brocard conjecture nor the eventual `ferreira_large_n` target follows from these estimates. Ferreira's claimed analytic continuation is not an input.
