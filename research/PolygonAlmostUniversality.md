# Almost universality and multiplicity for A287616

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Let

$$R(n)=\#\left\{(a,b,c)\in\mathbb Z_{\ge0}^3:
n=\frac{a(a+1)}2+\frac{b(3b+1)}2+\frac{c(5c+1)}2\right\}.$$

This is the counting sequence
[OEIS A287616](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A287/A287616.seq).
The following consequence of classical equidistribution gives an
ineffective almost-universality theorem, independently of any bounded
menu of descent moves.

**Theorem.** For every $\varepsilon>0$ there are constants
$c_\varepsilon>0$ and $n_\varepsilon$ such that

$$R(n)\ge c_\varepsilon n^{1/2-\varepsilon}
\qquad(n\ge n_\varepsilon).$$

In particular every sufficiently large integer has a representation
with the three variables nonnegative, and $R(n)\to\infty$.
The threshold is ineffective. The theorem does not determine the
remaining finite set of small inputs, nor which inputs have exactly
one representation. It imposes no primitivity condition on the
representing triples.

We prove a more precise genus-main-term formula below. This is a
written classical argument, not a Lean formalization.

## The shifted lattice and its level

Put

$$M=120n+23,\qquad
q(x_1,x_2,x_3)=60x_1^2+180x_2^2+300x_3^2,$$

$$A=\operatorname{diag}(120,360,600),\qquad
\mathbf h=(1/2,1/6,1/10).$$

Thus $q(x)=\tfrac12x^{\mathsf T}Ax$,
$A\mathbf h=(60,60,60)\in\mathbb Z^3$, and
$q(\mathbf h)=23$. The level in the convention of Duke and
Schulze-Pillot is

$$N=\operatorname{lcm}(240,720,1200)=3600,$$

since $NA^{-1}=\operatorname{diag}(30,10,6)$ is integral with
even diagonal. In particular

$$\gcd(M,N)=1,\qquad M\equiv7\pmod8.$$

For integral $a,b,c$,

$$q(a+1/2,b+1/6,c+1/10)
=120\left(\frac{a(a+1)}2+
\frac{b(3b+1)}2+\frac{c(5c+1)}2\right)+23.$$

Moreover each shifted coordinate is positive precisely when its
integer variable is nonnegative. No point of
$\mathbf h+\mathbb Z^3$ lies on a coordinate plane. Consequently
$R(n)$ counts exactly the points in this coset of norm $M$ in the
positive octant, rather than unrestricted signed representations.

## Local conditions for every input

Equivalently write

$$Q(u,v,w)=15u^2+5v^2+3w^2=M,$$

$$u=2a+1,\qquad v=6b+1,\qquad w=10c+1.$$

All the following are local constructions, so no sign condition is
being imposed on a $p$-adic solution.

- At $2$, take $v=w=1$. The remaining equation is
  $u^2=8n+1$, which has an odd root in $\mathbb Z_2$ because its
  right side is $1\pmod8$. Then $a=(u-1)/2\in\mathbb Z_2$.
- At $3$, take $u=w=1$. The equation is $v^2=24n+1$.
  Hensel lifting the root $1\pmod3$ gives $v\equiv1\pmod3$,
  so $b=(v-1)/6\in\mathbb Z_3$.
- At $5$, take $u=v=1$. The equation is $w^2=40n+1$.
  Hensel lifting the root $1\pmod5$ gives
  $c=(w-1)/10\in\mathbb Z_5$.

These points are nonsingular over $\mathbb Q_p$. In the original
shifted coordinates the indicated partial derivatives are respectively
$60u$, $60v$, $60w$, with valuations $2,1,1$ at the corresponding
primes. Thus their local representation densities are positive.

For $p\ge7$, the coset is simply $\mathbb Z_p^3$ and all three
coefficients of $q$ are units. For any target $m\in\mathbb F_p$,
the two sets

$$\{60x^2:x\in\mathbb F_p\},\qquad
\{m-300-180y^2:y\in\mathbb F_p\}$$

each have $(p+1)/2$ elements, so they intersect. Hence
$q(x,y,1)=m$ has a solution modulo $p$, with nonzero third
derivative $600$. Hensel lifting supplies a nonsingular local
representation of $M$. Applying the same argument to $m=0$ also
shows that $q$ is isotropic over $\mathbb Q_p$.

It follows that every local density is positive and any anisotropic
prime belongs to $\{2,3,5\}$. Since $M$ is coprime to $3600$, its
valuation at every such prime is zero. Its square part is also
coprime to $N$. Thus all the bounded-valuation and square-part
restrictions in the results used below hold throughout this
progression, including for nonsquarefree $M$.

## Elimination of the unary contribution

Use the congruence genus and congruence spinor genus of
Duke–Schulze-Pillot, with their modulus $N$. Let $G(M)$ and $S(M)$
denote their weighted genus and spinor-genus representation averages
for $q$, the coset $\mathbf h+\mathbb Z^3$, and norm $M$.
For example,

$$G(M)=
\left(\sum_{[q']\in\operatorname{gen}_Nq}o(q',N)^{-1}\right)^{-1}
\sum_{[q']\in\operatorname{gen}_Nq}
\frac{r(q',\mathbf h,M)}{o(q',N)}.$$

Here $r(q',\mathbf h,M)$ counts all points of the coset with that
norm, and $o(q',N)$ is the congruence automorphism count. These are
the averages in §2 of the cited paper, not an identification with a
different definition of lattice-coset spinor genus.

By [Duke–Schulze-Pillot, Lemma 4(ii), p. 55](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf#page=7),
the theta-series difference with coefficients $S(M)-G(M)$ belongs
to the unary theta subspace on $\Gamma_1(N)$.
Decompose into nebentypus components on $\Gamma_0(N)$.
[Kane–Kim, §2.2, equation (2.3)](https://arxiv.org/html/2211.03987v2#S2.SS2)
describes unary generators with squarefree index $t$ by the condition

$$4t\,m_\psi^2r^2\mid N,$$

where $m_\psi$ is the character modulus. Their Fourier exponents
are $t(r\ell)^2$. In particular the squarefree part of any exponent
in unary support divides $N$.

If such an exponent were $M$, coprimality with $N$ would force
$t=1$, making $M$ a square. But $M\equiv7\pmod8$, so this is
impossible. Therefore the unary coefficient vanishes identically
on the entire progression:

$$S(M)=G(M)\qquad(M=120n+23).$$

This argument removes every possible unary square class on the
progression. It does not merely discard a sparse exceptional subset,
and it does not assume that $M$ itself is squarefree.

## Genus size and the positive octant

The local conclusions above put every $M$ in the set of
[Duke–Schulze-Pillot, Lemma 5(i), pp. 55–56](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf#page=7).
It gives, for every $\eta>0$,

$$M^{1/2-\eta}\ll_\eta G(M)\ll_\eta M^{1/2+\eta}.$$

The lower bound uses Siegel's theorem and is ineffective. No global
primitive-representation assumption is required for this genus bound.

Let $\mathcal E=\{x\in\mathbb R^3:q(x)=1\}$ and let
$\Omega\subset\mathcal E$ be its positive octant. Its boundary is
piecewise smooth; it is a convex spherical sector after the diagonal
linear change to the unit sphere. Coordinate sign changes preserve
the normalized angular measure, so $\mu(\Omega)=1/8$.

[Duke–Schulze-Pillot, Theorem 3(ii), p. 56](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf#page=8)
applies to this fixed sector and coset. The printed power saving is
$1/175$. Substitution of $S(M)=G(M)$ gives the explicit main-term
formula

$$\boxed{\displaystyle
R(n)=\frac18G(120n+23)
 +O_\eta\bigl((120n+23)^{1/2-1/175+\eta}\bigr).}$$

The constants depend on the fixed form, coset, sector and $\eta$,
not on $n$. An interior spherical cap contained in the positive
octant would also suffice for the lower bound alone.

Given $\varepsilon>0$, choose
$\eta=\min\{\varepsilon/2,1/700\}$. The error is then of strictly
smaller order than the lower bound for $G(M)$, since
$1/175-2\eta>0$. For all sufficiently large $n$ it is at most
$G(M)/16$. Consequently

$$R(n)\ge G(M)/16\gg_\varepsilon
 M^{1/2-\eta}\gg_\varepsilon n^{1/2-\varepsilon}.$$

This proves the theorem, with an ineffective threshold. ∎

## Attribution and limits

The analytic input is due to **William Duke and Rainer Schulze-Pillot**,
[*Representation of integers by positive ternary quadratic forms and
equidistribution of lattice points on ellipsoids*, Inventiones
Mathematicae 99 (1990), 49–57](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf).
The unary-support description used above is explicitly recorded by
**Ben Kane and Daejun Kim** in
[*Theta series of ternary quadratic lattice cosets*](https://arxiv.org/abs/2211.03987).
Only their description of the unary modular-form space is needed;
no equality between their algebraic spinor-genus convention and the
congruence convention of Duke–Schulze-Pillot is assumed.

**Zhi-Wei Sun** proved universality with unrestricted integer
variables and proposed the nonnegative-variable conjecture in
[*Universal sums of three quadratic polynomials*](https://arxiv.org/abs/1502.03056),
published in Science China Mathematics 63 (2020), 501–520.
**Yichuan Cao, Dakai Guo, Ruichen Qiu, Ruyong Feng and Xiao-Shan Gao**
subsequently claimed the full all-input theorem in
[arXiv:2606.26035v1](https://arxiv.org/abs/2606.26035).
The argument here is an asymptotic specialization of the cited
classical theorems, with no priority claim. It does not depend on
that paper's finite-cover calculation or on a bounded descent
alternative; compare [PolygonDescentObstruction.md](PolygonDescentObstruction.md).

The conclusion counts all natural-variable representations. It makes
no additional claim that these triples are primitive, that the
remaining finite range can be bounded effectively, or that the exact
all-$n$ catalogued problem has been discharged. The analytic proof
has not been formalized in Lean, and finite numerical tests cannot
replace its ineffective threshold.
