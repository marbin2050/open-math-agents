# Primitive positive representations for sufficiently large A287616 parameters

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Put `M=120n+23`. Let R*(n) count the positive integral triples
`(u,v,w)` satisfying

```text
15u²+5v²+3w²=M,
u odd,   v≡1 (mod 6),   w≡1 (mod 10),
gcd(u,v,w)=1.                                                (1)
```

**Theorem.** For every ε>0 there are constants c_ε>0 and N_ε such
that

```text
R*(n) ≥ c_ε n^(1/2−ε)     for every n≥N_ε.                    (2)
```

In particular there is an N such that the actual good-third-coordinate
descent step `OeisA287616.conjecture.R1.H2.R1.H2.R1.H1` holds for
every input with n≥N. The theorem supplies primitive good triples,
not just unrestricted representations. No numerical N is obtained;
this does not settle that step for every n.

This is a classical application of the published ternary
equidistribution and genus-density theorems below. It is not a Lean
formalization or a new automorphic estimate. The point of this note
is to check the primitive refinement in the original integral
coordinates, including its residue classes, local scaling and positive
sector. It does not use a bounded cover by rational moves.

## 1. The published analytic inputs and their scope

We use **W. Duke and R. Schulze-Pillot**, *Representation of integers
by positive ternary quadratic forms and equidistribution of lattice
points on ellipsoids*, Invent. Math. 99 (1990), 49–57,
[authors' primary PDF](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf).
The inputs are Theorem 2(i), Lemmas 4 and 5(i), and Theorem 3(i),(ii).
In their notation, the quadratic form is `q(x)=xᵀAx/2`, its level
is N, and h is in its dual lattice with integral q(h).

The genus average has the local-density product. Lemma 4 identifies
the spinor-genus correction as unary theta and the remaining cusp
part as orthogonal to unary theta. Theorem 3 gives power-saving
errors for the total count and for a fixed convex angular region:
the respective exponents are `1/2−1/28+η` and `1/2−1/175+η`, for
any η>0, under its stated restrictions on the square part at primes
dividing the level. Lemma 5(i) gives the genus lower bound
`≫_η m^(1/2−η)` when local densities are positive and anisotropic
prime divisibility is bounded. Its lower-bound constant is ineffective.

For the unary-support statement we also use the explicit unary basis
in **B. Kane and D. Kim**, [*Theta series of ternary quadratic lattice
cosets*, arXiv:2211.03987v2](https://arxiv.org/html/2211.03987v2),
§2.2, formula (2.3); their Theorem 1.2 and Remarks 1.3 discuss the
coset decomposition and the relation to the Duke–Schulze-Pillot
congruence formulation. We use the latter's congruence genus and
density normalization throughout, rather than identifying two
different definitions of genus without explanation.

All these are cited analytic inputs, not assertions proved in Lean
here. The checks below explain why they apply to every coset needed
for primitivity.

## 2. A fixed form and eight residue cosets

Set

```text
q(x₁,x₂,x₃)=60x₁²+180x₂²+300x₃²,
A=diag(120,360,600),    N=3600,
h_r=(r/2,r/6,r/10),    r∈(Z/30Z)^×.
```

Represent r by one of `1,7,11,13,17,19,23,29`. The level calculation
is exact: N is the least positive integer for which `NA⁻¹` is
integral with even diagonal. Also

```text
Ah_r=(60r,60r,60r),    q(h_r)=23r²∈Z.
```

Thus all eight shifts meet the dual-lattice and integrality hypotheses
at the same level. The change of coordinates

```text
(u,v,w)=(2x₁,6x₂,10x₃)
```

identifies `x∈h_r+Z³` with the original integral congruences
`u≡r mod 2`, `v≡r mod 6`, `w≡r mod 10`. In particular r=1 is
the desired residue condition.

Let Ω be the positive octant on the ellipsoid q=1, with normalized
angular measure `μ(Ω)=1/8`. Coordinate sign changes preserve q and
the angular measure. Its boundary consists of coordinate-plane arcs.
No point in any of the eight integral cosets has a zero coordinate,
so counting in the closed octant gives exactly the strict positivity
condition. The octant is a fixed convex angular region with
piecewise smooth boundary, as required in the cited theorem.

Write R_r(m;Ω) for the corresponding count in `h_r+Z³` of norm m
whose normalized direction lies in Ω. Write E_r(m) for the genus
average in the cited congruence formulation.

Suppose `d²|M`, and let `r≡d⁻¹ mod 30`. Since `(M,30)=1`, d is a
unit modulo 30. Then

```text
m=M/d² is coprime to N and m≡7 (mod 8),
m≡23r² (mod 120).                                          (3)
```

For the last congruence, `dr≡1 mod 30` implies `d²r²≡1 mod 120`,
because the square of an odd integer is unchanged modulo 120 upon
adding 30 to it.

The square part of m is therefore prime to N. This satisfies the
Duke–Schulze-Pillot square-part restriction. Unary theta components
at level N are supported on `t s²` with the squarefree part t
supported at primes dividing N: formula (2.3) above requires
`4t m_ψ²u²|N` after decomposition into characters. If `(m,N)=1`,
only t=1 could contribute. But m is not a square, since `m≡7 mod 8`.
Hence its unary coefficient is zero.

The spinor-genus and genus coefficients coincide at every m in (3).
The cited angular asymptotic consequently gives, for any η>0,

```text
R_r(m;Ω)=μ(Ω)E_r(m)+O_η(m^(1/2−δ+η)),    δ=1/175.            (4)
```

There are only eight r, so the error constant can be chosen uniformly
over them. Enlarging it at finitely many small m makes (4) valid
for every positive m in (3), which is useful when summing over d.

## 3. Local densities, including the bad primes

Normalize the p-adic density by

```text
α_p(r,m)=lim_{k→∞} p^(−2k)
  #{z mod p^k : q(z+h_r)≡m (mod p^k)}.
```

The polynomial being counted is integral:

```text
q(z+h_r)=60a²+180b²+300c²+60r(a+b+c)+23r².                   (5)
```

For p=2,3,5 and the admissible targets `m≡23r² mod 120`, one has

```text
α₂(r,m)=8,    α₃(r,m)=3,    α₅(r,m)=5.                      (6)
```

These constants can be checked directly, without invoking global
representability. At 2, fix b,c and divide the a-equation by 4.
It is `a(a+r)≡R mod 2^(k−2)`, with R even. Its derivative `2a+r`
is odd, and it has one Hensel root from each residue a=0,1 modulo 2.
For k≥3 there are consequently eight a modulo 2^k, giving density 8.
At 3, use the b-equation divided by 3. Its polynomial is
`60b²+20rb`, with unit derivative modulo 3, and a unique root
modulo `3^(k−1)`; b modulo 3^k has three lifts. At 5 the analogous
c-polynomial is `60c²+12rc` after division by 5, with unit
derivative and five lifts. This proves (6).

For every good prime p∤30 the coset is simply Z_p³, and q is
unimodular. A nondegenerate ternary quadratic form over F_p has
p² zeros, including the zero vector, and represents every nonzero
value nonsingularly. Thus all its local target densities are positive.
One elementary reason for isotropy is that the two sets of values of
two one-variable squares, each of size `(p+1)/2`, intersect after a
translation. In an isotropic basis the form is `XY+cZ²`; counting
the solutions gives p² zeros directly.

The primes at which q can be anisotropic are therefore among 2,3,5.
M has valuation zero at each of them. Positivity (6) and the good-prime
calculation verify all the hypotheses of the genus lower bound:

```text
E₁(M) ≫_η M^(1/2−η)     for every η>0.                       (7)
```

We next check exactly how the density factors transform under division
by d². At a bad prime p, multiplication by d is a Haar-measure-preserving
bijection

```text
d(h_r+Z_p³)=h₁+Z_p³,
```

since d is a p-adic unit and `dh_r−h₁` is integral. It takes the
equation of norm `M/d²` to that of norm M. In particular
`α_p(r,M/d²)=α_p(1,M)` with no index factor. At every p∤d the same
identity holds: at good primes both cosets are Z_p³ and multiplication
by d is again a unit change of variables.

For p|d, write `d=pe`. When μ(d)≠0, e is a p-adic unit and p∤30.
Consequently

```text
α_p(r,M/d²)=α_p(0,M/p²),                                   (8)
```

where the zero denotes the unshifted good-prime lattice. Below we
abbreviate this good-prime density by α_p(m).

## 4. Exact primitive local factors and the factor p⁻¹

For a good prime define β_p(M) by restricting to solutions that are
not all divisible by p. If `p²∤M`, all solutions already satisfy this
restriction. If `p²|M`, the exact relation is

```text
β_p(M)=α_p(M)−p⁻¹α_p(M/p²).                                 (9)
```

To see the factor precisely, put x=py in solutions modulo p^k with
all three coordinates divisible by p. A solution of
`q(y)=M/p² mod p^(k−2)` has p³ lifts for y modulo `p^(k−1)`.
Therefore its contribution after multiplication by `p^(−2k)` is
`p⁻¹` times the normalized density at modulus `p^(k−2)`. This is
why p⁻³, the coordinate-volume factor alone, would be incorrect:
the quadratic equation loses two powers of p as well.

For p|M, exactly p²−1 nonzero vectors modulo p solve q(x)=0.
Each is nonsingular and has `p^(2(k−1))` lifts solving the prescribed
norm congruence modulo p^k. Hence

```text
β_p(M)=1−p⁻²     whenever p|M.                               (10)
```

For a unit target, finite-field counting gives
`α_p(M)=1+χ_p(−M)/p`, since `det(diag(60,180,300))=1800²` is a
square. More generally (9),(10) give the recurrence

```text
α_p(M)=1−p⁻²+p⁻¹α_p(M/p²),   if p²|M;
α_p(M)=1−p⁻²,                 if p|M and p²∤M.
```

Starting from a unit target proves the uniform bounds

```text
1−1/p ≤ α_p(M) ≤ 1+1/p
```

for every valuation of M at p. It follows that

```text
β_p(M)/α_p(M) ≥ 1−1/p,   if p²|M.                            (11)
```

At bad primes no primitive correction is needed in the original
integral variables: a common divisor 2,3 or 5 would force its square
to divide M, which is impossible.

## 5. Möbius inversion in the original integral coordinates

Primitivity here means `gcd(u,v,w)=1`; it does not mean primitivity
of the three translated integer parameters in (5). Möbius inversion
in the original variables gives the exact identity

```text
R*(n)=Σ_{d²|M} μ(d) R_{d⁻¹ mod 30}(M/d²;Ω).                  (12)
```

Indeed dividing a triple whose three coordinates are divisible by d
gives integral coordinates with residues `d⁻¹ mod 2,6,10`, exactly
the indicated coset. This extra integral-coordinate condition is
essential; merely dividing an arbitrary rational coset vector is
not the asserted bijection. Conversely multiplication by d returns
a triple in the original residue class.

The angular region is unchanged: if x has norm M and x=dy, then
`x/√M=y/√(M/d²)`. Thus all terms use the same Ω and the same
angular measure 1/8. Applying (4), the accumulated error satisfies

```text
Σ_{d²|M} O_η((M/d²)^(1/2−δ+η/2))
    = O_η(M^(1/2−δ+η)),                                    (13)
```

by applying (4) with η/2 and using `τ(M)≪_η M^(η/2)`. The finitely many cosets,
rather than a family of increasing conductor, are crucial here.

It remains to identify the Möbius combination of genus terms; taking
a difference of two lower bounds would not suffice. The mass formula
has a common real factor `c_q√m`, independent of the residue coset,
times its local densities. Equations (8) and the unit-scaling
identities therefore give, for squarefree d with `d²|M`,

```text
E_{d⁻¹}(M/d²)/E₁(M)
  = ∏_{p|d} [p⁻¹α_p(M/p²)/α_p(M)].                          (14)
```

The p⁻¹ here is the real scaling `√(M/d²)/√M=1/d`, distributed
over p|d; the p-adic factors at p∤d, including every bad prime,
are identical. This is a finite comparison of positive Euler
products, so it requires no rearrangement of a conditionally
convergent infinite product.

Expanding the finite product over primes with `p²|M` now yields

```text
B*(M):=Σ_{d²|M} μ(d)E_{d⁻¹}(M/d²)
      =E₁(M)∏_{p²|M} [1−p⁻¹α_p(M/p²)/α_p(M)]
      =E₁(M)∏_{p²|M} β_p(M)/α_p(M).                         (15)
```

This is the primitive-density product in the original coordinates.
Every prime appearing in these products is good. By (11),

```text
∏_{p²|M} β_p(M)/α_p(M)
  ≥ ∏_{p²|M}(1−1/p) ≥ 2^(−ω(M)) ≥ 1/τ(M) ≫_η M^(−η).        (16)
```

Combining (7) and (16) gives `B*(M)≫_η M^(1/2−η)` for any η>0,
after renaming the exponent. Equations (4),(12),(13) give the
primitive angular asymptotic

```text
R*(n)=(1/8)B*(M)+O_η(M^(1/2−1/175+η)).                       (17)
```

Choose η sufficiently small in comparison with 1/175 and the desired
ε. The error is then smaller than half the positive main term for
every sufficiently large M in the progression. Since `M=120n+23`,
this proves (2).

## 6. Consequence for the actual descent leaf

The theorem gives a primitive positive good triple for every
sufficiently large n, independent of the representation supplied
as an input to H1. Its official score is zero. Every input to that
leaf has bad middle coordinate and therefore score at least five.
All nonnegative representations of M have coordinate sum less than
`3M+1`. The official rank is

```text
score·(3M+1)+u+v+w.
```

The new good triple thus has smaller rank than any such input, and
it has exactly the required gcd and residue properties. This proves
the claimed sufficiently-large-n version of H1, without a claim
about a bounded-length word in the prescribed moves.

## 7. Provenance, finite checks and limitations

Sun's [*Universal sums of three quadratic polynomials*,
arXiv:1502.03056v8](https://arxiv.org/abs/1502.03056v8) proves the
all-integer variant and states the nonnegative-variable conjecture.
Almost-universality through lattice cosets is an established method;
related polygonal work includes Haensch and Kane,
[*Almost universal ternary sums of polygonal numbers*](https://arxiv.org/abs/1607.06573v4).
That paper's equal-polygonal-order, all-integer setting should not
be confused with the positive mixed-order primitive count here.
Cao, Guo, Qiu, Feng and Gao [report a proof of the whole nonnegative
root in arXiv:2606.26035v1](https://arxiv.org/abs/2606.26035v1).
The argument of this note relies instead on the stated classical
asymptotic inputs and explicit local calculations, not their finite
bounded-word cover. No novelty or priority claim is made for those
general theorems or for the existence problem.

Independent exact modular counting corroborated (6) for all eight
cosets: moduli `2^k`, k=3,…,6; `3^k`, k=1,…,4; and `5^k`,
k=1,…,3. There were respectively 960, 960 and 1,240 checked
coset/target pairs. At each of p=7,11,13,17, every target modulo
p² was checked for the unit density and the subtraction of the
p³ imprimitive lifts, verifying (9),(10) at that finite precision.
All checks passed with integer arithmetic. These checks are finite
corroborations; the unrestricted assertions follow from the proofs
in §§3–5, not extrapolation.

The genus lower bound uses Siegel's ineffective estimate. Consequently
this argument gives no explicit N_ε, no finite list of all remaining
exceptions, and no completion of the full official H1. All analytic
inputs are expressly cited classical results. There is no claim of
a Lean proof or a project-checker verdict for this manuscript.
