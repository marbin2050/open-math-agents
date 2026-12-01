# An exact two-logarithm counting bound for A235334

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Let $P(n)$ mean that $a+b$ is a square for every pair of positive
integers $a,b$ with $ab=n$, as in [OEIS A235334](https://oeis.org/A235334).
Put

$$C(T)=\#\{2\le t\le T:P(4t^4-1)\},\qquad
N(X)=\#\{1\le n\le X:P(n)\}.$$

**Theorem 1.** As $T,X\to\infty$,

$$\boxed{\displaystyle C(T)\ll\frac{T}{(\log T)^2},\qquad
N(X)\ll\frac{X^{1/4}}{(\log X)^2}.}$$

The implied constants are absolute. These are unconditional upper
bounds for **all** terms. Neither the conjectured twin-prime
characterization nor infinitude of the sequence is assumed or proved.
The two logarithms match the usual upper-counting scale for two
simultaneous prime values; an upper bound is not a twin-prime theorem.

This improves the exponent $2-\varepsilon$ in
[QuarticNearTwinBound.md](QuarticNearTwinBound.md). The new ingredient
is a uniform global bound for each fixed divisor, obtained from
published integral-point estimates. The normalization and sieve
framework were already used in
[QuarticCountingBound.md](QuarticCountingBound.md) and the project's
merged reductions. No novelty or Lean-verification claim is made for
the analytic argument.

## 1. A uniform theorem for every fixed divisor

**Theorem 2.** For every $\varepsilon>0$,

$$\#\{(t,y)\in\mathbb Z_{>0}^2:
d y^2=4t^4+d^2-1\}\ll_\varepsilon d^\varepsilon
\qquad(d\ge2).$$

The constant is uniform in $d$. There is **no** upper bound on $t$
or $y$ in this statement. In particular every fixed $d\ge2$ divides
only $O_\varepsilon(d^\varepsilon)$ normalized terms satisfying $P$,
globally across the entire sequence.

To see why the equation occurs, if $d\mid4t^4-1$ and $P(4t^4-1)$,
write $y^2=d+(4t^4-1)/d$. Multiplication by $d$ gives precisely
the equation in Theorem 2, with a unique positive $y$.

For its proof set

$$A_d=4d^2(d^2-1),\qquad
\mathcal E_d:\ Y^2=X^3+A_dX.$$

The map

$$X=4dt^2,\qquad Y=4d^2ty$$

takes every solution of Theorem 2 to an integral point of this
affine Weierstrass model. Indeed the exact polynomial identity is

$$Y^2-X^3-A_dX
=16d^3t^2\bigl(dy^2-4t^4-d^2+1\bigr).$$

For a fixed $d$, the map is injective on positive $(t,y)$: $X$
determines $t$ uniquely, and then $Y$ determines $y$. Its discriminant is

$$\Delta_d=-64A_d^3=-2^{12}d^6(d^2-1)^3\ne0,$$

$$|\Delta_d|<2^{12}d^{12}.$$

The point $(0,0)$ is a nonidentity rational point of order two.

### Integral models and the rank bound

**Alpöge–Ho, Theorem 1.1**, in
[*The second moment of the number of integral points on elliptic
curves is bounded*](https://arxiv.org/html/1807.03761v3#S1),
applies to an arbitrary affine integral model
$y^2=x^3+Ax+B$ with nonzero discriminant. Writing $r$ for its
rational Mordell–Weil rank, it gives

$$\#\mathcal E_{A,B}(\mathbb Z)\ll
2^r\prod_{p^2\mid\Delta}
\min\left(4\left\lfloor\frac{\nu_p(\Delta)}2\right\rfloor+1,
7^{128}\right).$$

In particular this theorem does **not** require our model
$\mathcal E_d$ to be minimal.

**Francesco Naccarato, Lemma 3.1**, in
[*Counting rational points on elliptic curves with a rational
2-torsion point*](https://arxiv.org/pdf/2105.04032#page=3),
gives $r\le2\omega(\Delta_0)+2$ for a quasi-minimal short model
with rational two-torsion. Here $\omega$ counts distinct prime factors.

We apply that rank estimate to an isomorphic model, rather than
silently assuming that $\mathcal E_d$ is quasi-minimal. Write
$A_d=v^4A_0$, with $v>0$ and $A_0$ fourth-power-free. Scaling by
$(X,Y)=(v^2x,v^3y)$ gives $y^2=x^3+A_0x$. At every $p\ge5$,
its invariant $c_4=-48A_0$ has valuation below four, so the model
is minimal there, hence quasi-minimal in the convention of
Naccarato's equation (4). The rank and rational two-torsion are
unchanged. Its discriminant $-64A_0^3$ has prime support contained
in that of $\Delta_d$. Thus

$$r(\mathcal E_d/\mathbb Q)\le2\omega(\Delta_d)+2.$$

Applying Alpöge–Ho to the **original** affine model now gives

$$\#\mathcal E_d(\mathbb Z)
\ll K^{\omega(\Delta_d)},\qquad K=4\cdot7^{128}.$$

Only the rank estimate was transferred between models; no assumption
that the scaling preserves all integral points in both directions
has been made.

For any fixed $K$ and $\eta>0$,

$$K^{\omega(m)}\ll_\eta |m|^\eta.$$

This is elementary: absorb the finitely many primes
$p\le K^{1/\eta}$ into the constant, and use $K\le p^\eta$ for
every remaining prime divisor. Take $\eta=\varepsilon/12$ and
use the discriminant bound above. Injectivity proves Theorem 2. ∎

## 2. Small prime divisors occur only finitely often, uniformly

Define the global set

$$\mathcal A(Y)=\{t\ge2:P(4t^4-1),\text{ some prime }p\le Y
\text{ divides }4t^4-1\}.$$

Theorem 2 and a union bound, without any restriction on the size of
$t$, yield

$$\boxed{\displaystyle
\#\mathcal A(Y)\ll_\varepsilon Y^{1+\varepsilon}\quad(Y\ge2).}$$

Indeed sum the bound $O_\varepsilon(p^\varepsilon)$ over
$p\le Y$, or simply over all integers from $2$ to $Y$.
The implied constant is independent of every height cutoff.

For example, for each fixed $0<\delta<1$, the number of valid
$t\le T$ with least prime factor at most $T^{1-\delta}$ is
$O_\delta(T^{1-\delta/2})$, by taking
$\varepsilon=\delta/2$. This is an absolute exceptional-count
bound, not a relative-density statement requiring a lower bound
for $C(T)$.

For the main theorem use just $\varepsilon=1$ and

$$z=T^{1/8}.$$

The valid parameters with any prime divisor at most $z$ number
$O(z^2)=O(T^{1/4})$. Every remaining valid parameter belongs to
the ordinary sifted set

$$S(T,z):=\#\{1\le t\le T:p\nmid F(t)\text{ for every prime }p\le z\},
\qquad F(t)=4t^4-1.$$

All constants in this reduction are fixed. There is no growing
auxiliary modulus, subgroup, or exceptional-prime budget.

## 3. A dimension-two upper sieve

For an odd prime $p$, the two factors $2t^2-1$ and $2t^2+1$
have disjoint roots modulo $p$. Their total number is

$$\rho(p)=2+\left(\frac2p\right)+\left(\frac{-2}p\right),$$

$$\begin{array}{c|rrrr}
p\pmod8&1&3&5&7\\\hline
\rho(p)&4&2&0&2.
\end{array}$$

Also $\rho(2)=0$, and $\rho(p)<p$ for every prime. For squarefree
$m$, extend $\rho$ multiplicatively. The Chinese remainder theorem
gives the exact distribution with a uniform remainder,

$$\#\{1\le t\le T:m\mid F(t)\}
=\frac{T\rho(m)}m+O(\rho(m)).$$

Mertens' theorem in the four fixed reduced classes modulo $8$ gives

$$\sum_{p\le w}\frac{\rho(p)}p=2\log\log w+O(1).$$

See **K. S. Williams**, [*Mertens' Theorem for Arithmetic Progressions*,
Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).
The weights $4,2,0,2$ have average two. Primes of root count zero
are omitted in all sieve products below.

Here are truncation and error details, using the same optimized
Selberg sieve as the earlier counting note. Put

$$g(p)=\rho(p)/p,\qquad h(p)=g(p)/(1-g(p)),$$

extend $h$ multiplicatively on squarefree integers, and set
$h(m)=0$ otherwise. Let $G(z)=\sum_{m\le z}h(m)$.
[Tao, sieve notes, Lemma 29 and Theorem 30](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)
give optimized square weights $\lambda_m$, supported on $m\le z$,
with $\lambda_1=1$, $|\lambda_m|\le1$, and quadratic main term
$1/G(z)$. Expanding their square and using the CRT remainder yields

$$S(T,z)\le\frac{T}{G(z)}+O(z^4).$$

For this deliberately elementary error bound, there are at most
$z^2$ ordered weight pairs, their least common multiples are at
most $z^2$, and $\rho([r,s])\le[r,s]\le z^2$.

To bound $G(z)$ from below, put $w=z^{1/32}$ and expand

$$E(w)=\prod_{p\le w}(1+h(p))
=\prod_{p\le w}(1-\rho(p)/p)^{-1}\asymp(\log w)^2.$$

The last comparison follows from the fixed-class Mertens estimate
and convergence of the quadratic error in the logarithm of the
product. Its expansion has positive weights $h(m)$ on all
squarefree products of primes at most $w$, without a size restriction.
Normalize by $E(w)$ to obtain a probability distribution. Its mean
value of $\log m$ is

$$\sum_{p\le w}\frac{h(p)}{1+h(p)}\log p
=\sum_{p\le w}\frac{\rho(p)\log p}{p}
\le4\sum_{p\le w}\frac{\log p}{p}
\le8\log w=\tfrac14\log z$$

for all sufficiently large $z$, by the classical first Mertens
estimate. Markov's inequality places at least three quarters of
the weight on $m\le z$. Hence

$$G(z)\ge\tfrac34E(w)\gg(\log z)^2.$$

This explicitly justifies truncating the Euler product; it is not
being identified with the truncated sum. With $z=T^{1/8}$ we get

$$S(T,z)\ll\frac{T}{(\log T)^2}+T^{1/2}.$$

Adding the $O(T^{1/4})$ small-prime exceptional parameters proves
the asserted bound for $C(T)$.

## 4. Return to the original sequence

The standard normalization is short. For $n>3$ satisfying $P$,
the pair $(1,n)$ gives $n+1=s^2$. The positive pair
$(s-1,s+1)$ then gives $2s=z_0^2$. Thus $z_0$ is even,
$s=2t^2$, and $n=4t^4-1$ with $t\ge2$. The positive parameter
$t$ is unique. This is the normalization already used in the
[merged R2 contribution](https://github.com/lefttosolve2/open-math-agents/pull/116707).

For $n\le X$ it gives $t\le((X+1)/4)^{1/4}$. The bound for
$C(T)$ therefore proves the bound for $N(X)$, with the finitely
many $n\le3$ contributing $O(1)$. ∎

## 5. A two-almost-prime consequence

Write $\Omega(m)$ for the number of prime factors counted with
multiplicity. For every $\varepsilon>0$, all but
$O_\varepsilon(T^{2/3+\varepsilon})$ valid parameters $t\le T$
satisfy

$$\Omega(2t^2-1)\le2,\qquad \Omega(2t^2+1)\le2.$$

If either factor had at least three prime factors counted with
multiplicity, its least prime divisor would be at most
$(2T^2+1)^{1/3}$. Apply the global bound for $\mathcal A(Y)$
with this $Y$ and with the exponent there equal to
$3\varepsilon/2$.

This argument does not require squarefreeness. Using the earlier
squarefreeness theorem in the merged R2, the conclusion can also be
phrased as follows: outside that exceptional set, each quadratic
factor is either prime or a product of two **distinct** primes.
Equivalently, among normalized terms $3<n\le X$ there are only
$O_\varepsilon(X^{1/6+\varepsilon})$ exceptions to this statement,
after renaming $\varepsilon$.

Neither conclusion says that both factors must always be prime,
and neither proves that infinitely many valid parameters exist.
The global fixed-divisor estimate and analytic counting theorem are
classical deductions from the cited papers, not new Lean theorems
or assertions of external academic validation.
