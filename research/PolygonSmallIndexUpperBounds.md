# A287616: primitive representations with one or two uniformly small indices

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Let

```text
T(x)=x(x+1)/2,  P(y)=y(3y+1)/2,  H(z)=z(5z+1)/2.
```

**Theorem.** For every ε>0 there are constants C_ε,N_ε such that
every integer n≥N_ε has the following representations by nonnegative
integers, all primitive in the sense
`gcd(2x+1,6y+1,10z+1)=1`.

1. For each choice of a single index among x,y,z, there is a
   representation `n=T(x)+P(y)+H(z)` in which that index is at most

   ```text
   C_ε n^(1/2−1/175+ε).                                     (1)
   ```

2. For each choice of a pair of indices among x,y,z, there is a
   representation in which **both** chosen indices are at most

   ```text
   C_ε n^(1/2−1/350+ε).                                     (2)
   ```

The representation can depend on the chosen index or pair. The
theorem does not claim that all three indices simultaneously obey
either bound. The threshold is ineffective; this is a deduction from
published uniform angular estimates, not a Lean theorem, an effective
algorithm, or a full all-input solution of the official descent leaf.

## 1. The original uniformity statement, read in the facsimile

The primary source is W. Duke and R. Schulze-Pillot,
[*Representation of integers by positive ternary quadratic forms
and equidistribution of lattice points on ellipsoids*, Invent. Math.
99 (1990), 49–57](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf).
On printed p.56, PDF page 8, Theorem 3(ii) estimates representations
in a convex region ℱ with piecewise smooth boundary on the fixed
ellipsoid. Immediately below the formula, its final sentence reads:

> The implied constants depend only on ε and N.

Here ε is the positive error exponent and N is the level, **not**
the angular region ℱ. This was checked directly on a rendering of
the original PDF; the OCR's ambiguous symbol was not used to decide
uniformity. The domain definition is on printed p.50, PDF page 2.
Lemma 1(iii) there has approximation constants depending only on s,
and Lemma 3 on printed p.52, PDF page 4, bounds the nonconstant
harmonic terms with constants depending on ε,S,q. These preceding
statements support the same absence of angular dependence.

We keep the form, level and square-part restriction fixed below.
Consequently Theorem 3(ii) applies to a different eligible region at
each norm, not merely to a region fixed before the norm tends to
infinity. This is the essential distinction from qualitative
equidistribution in a fixed sector.

## 2. Transfer to the eight original-coordinate cosets

Set M=120n+23 and Q(u,v,w)=15u²+5v²+3w². Completing the squares
identifies the desired representations with positive integral triples
of norm M in the residues

```text
u odd,   v≡1 (mod6),   w≡1 (mod10).                          (3)
```

Use the fixed lattice form and eight shifts

```text
q(a,b,c)=60a²+180b²+300c²,
A=diag(120,360,600),  N=3600,
h_r=(r/2,r/6,r/10),   r∈(Z/30Z)^×.                          (4)
```

Under `(u,v,w)=(2a,6b,10c)`, the norm-q ellipsoid becomes the
norm-Q ellipsoid by a fixed linear transformation. We use its
transported normalized angular measure μ. A region cut out by
homogeneous linear inequalities is a spherical convex region after
rescaling the ellipsoid to the unit sphere; its piecewise smooth
boundary is allowed by the theorem. All regions below lie in the
positive octant, so there is no antipodal ambiguity.

The [primitive asymptotic note](PolygonPrimitiveAsymptotic.md), §§2–5,
checks the dual-lattice conditions, level, local densities, original
meaning of primitivity and unary-support hypotheses for all eight
cosets. For an admissible target m in coset r,
`m≡23r² (mod120)`. Such m is coprime to N and is 7 modulo 8.
Thus the square part at every prime dividing N is trivial; the fixed
finite-set restriction in Duke–Schulze-Pillot is satisfied. Their
spinor correction has no unary coefficient on these targets, so
the spinor-genus main term is the genus main term. The unary support
used here is the explicit basis in Kane and Kim,
[§2.2, formula (2.3)](https://arxiv.org/html/2211.03987v2#S2.SS2).

Writing δ=1/175 and E_r(m)>0 for that genus coefficient, the result
is, for every η>0,

```text
R_r(m;Ω)=μ(Ω)E_r(m)+O_η(m^(1/2−δ+η)),                      (5)
```

uniformly over the eligible convex regions Ω and over the eight r.
The latter uniformity follows by taking a maximum over eight constants.
If necessary, finitely many small admissible m can be included by
enlarging the constant: their full representation counts bound the
error for every Ω, while 0≤μ(Ω)≤1. This is useful in the sum below.

## 3. Uniform primitivity, including a region that depends on M

Fix M and one eligible Ω, possibly selected using M. Dividing a triple
by a common positive integer d does not change its direction:

```text
(u,v,w)/√M = ((u,v,w)/d)/√(M/d²).
```

Möbius inversion in the original integral coordinates therefore gives
the exact identity

```text
R*(M;Ω)=Σ_{d²|M} μ_Mob(d) R_{d⁻¹ mod30}(M/d²;Ω).            (6)
```

The same region Ω, rather than a new region chosen from M/d², is
used in **every term**. Each d is coprime to 30. The admissibility
and square-part hypotheses checked in §2 continue to hold for every
term.

Let B*(M) be the primitive genus product established in §5 of the
linked earlier note. In particular

```text
Σ_{d²|M} μ_Mob(d)E_{d⁻¹}(M/d²)=B*(M),
B*(M) ≫_η M^(1/2−η)          for every η>0.                  (7)
```

The factor p⁻¹ in the local imprimitive subtraction and the identical
real angular measure under division are already accounted for in
that identity; no new local-density normalization is introduced here.
Summing (5) in (6), and absorbing a divisor bound into η, gives

```text
R*(M;Ω)=μ(Ω)B*(M)+O_η(M^(1/2−δ+η)),                        (8)
```

**uniformly in Ω**. Explicitly one can apply (5) with η/2 and use
`#{d:d²|M}≤τ(M)≪_η M^(η/2)`. The exponent of M/d² is positive
when η is small, so this bounds the error by the displayed quantity.
Equation (7) uses the ineffective genus lower bound. Uniform angular
error constants do not remove that ineffectivity.

## 4. Convex sectors of controlled measure

Work on the Q-unit ellipsoid in positive coordinates. To make w small,
use the cone

```text
u>0,   u≤v≤2u,   (ξ/2)u≤w≤ξu,    0<ξ≤1.                    (9)
```

Its intersection Ω₁(ξ) with the ellipsoid is convex in the spherical
sense above. Its measure satisfies

```text
c₁ξ ≤ μ(Ω₁(ξ)) ≤ C₁ξ,                                     (10)
```

with fixed positive constants. One direct verification parameterizes
directions by `(1,s,t)`, with 1≤s≤2 and ξ/2≤t≤ξ. After the fixed
diagonal rescaling to the sphere, the angular Jacobian is a smooth
positive function bounded above and below on the compact rectangle
`1≤s≤2,0≤t≤1`. On the norm-M ellipsoid, w≤ξu≤ξ√(M/15).

To make v and w small together, use

```text
u>0,   (ξ/2)u≤v≤ξu,   (ξ/2)u≤w≤ξu.                        (11)
```

The same parameterization on `ξ/2≤s,t≤ξ` gives a convex sector
Ω₂(ξ) with

```text
c₂ξ² ≤ μ(Ω₂(ξ)) ≤ C₂ξ².                                    (12)
```

Both v and w are at most ξ√(M/15). Permuting the roles of the
coordinates gives the corresponding sectors for any specified one
or two coordinates. The unequal fixed coefficients only change the
constants; there are finitely many choices.

## 5. Choosing the shrinking widths

It is enough to prove the result for `0<ε<δ/4`, since a bound with
a smaller positive ε implies the assertion for a larger one. Use
η=ε/4 in (7),(8).

For one specified coordinate take

```text
ξ=M^(−δ+ε).
```

By (7),(10), the main term in (8) is at least a positive constant
times `M^(1/2−δ+3ε/4)`, while the error is
`O_ε(M^(1/2−δ+ε/4))`. The former dominates for all sufficiently
large M. Thus the sector contains a primitive positive representation,
whose specified coordinate is `O(M^(1/2−δ+ε))`.

For two specified coordinates take

```text
ξ=M^(−δ/2+ε).
```

Equations (7),(12) make the main term at least a positive constant
times `M^(1/2−δ+7ε/4)`, again exceeding the same error. Both
chosen coordinates are `O(M^(1/2−δ/2+ε))`. Their positive original
residue conditions are already enforced in (6); there is no separate
rounding or sign-selection step.

Finally M=120n+23 is comparable to n for n≥1, and each polygonal
index is an affine function with positive fixed denominator of its
original coordinate: x=(u−1)/2, y=(v−1)/6, z=(w−1)/10.
This proves (1),(2). The maxima of the finitely many constants and
thresholds cover every choice of index or pair. The proof in fact
gives many primitive representations in the indicated sectors,
but no count is needed for the asserted existence bounds.

## 6. Interpretation and reproducibility of the source check

The [simultaneous small-coordinate obstruction](PolygonSmallCoordinates.md)
constructs infinitely many n for which every representation has all
three indices larger than c log n. The present power-saving upper
bounds are compatible with that lower obstruction. They show that a
fixed-coordinate search window can grow sublinearly in √n, but do
not justify a constant window such as the finite z≤55 certificate.

The facsimile inspected was the original nine-page author PDF linked
in §1, SHA256
`190802e360bc34a1ffb215d9da4b5b6d5bf95897aa02c888381a067b754ca468`.
The relevant pages are PDF pages 2,4,8 (printed pages 50,52,56).
Rendering at 2.5 pixels per PDF point made the final ε and N legible.
The formula and preceding lemmas were inspected as images, not merely
searched in extracted text. The theorem supplies the uniformity;
no numerical experiment is offered as evidence for it.

This is a written classical corollary, with all primitivity and
shrinking-region steps made explicit. It introduces no new spectral
estimate and makes no priority claim for the published angular
method or its applications. No frozen companion note, Lean source,
repository history, or public project state was changed.
