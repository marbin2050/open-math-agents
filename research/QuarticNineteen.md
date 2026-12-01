# The complete 19-divisibility slice of A235334

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Let $P(n)$ mean that $a+b$ is a square for every pair of positive integers
$a,b$ with $ab=n$, as in [OEIS A235334](https://oeis.org/A235334).
The following is an unrestricted slice, with no bound on $n$:

$$\boxed{\ n>3,\quad19\mid n,\quad P(n)\qquad\Longleftrightarrow\qquad n=323.\ }$$

The new arithmetic exhaustion used here is

$$9u^4+10=19v^2,\quad u,v\in\mathbb Z
\qquad\Longleftrightarrow\qquad |u|=|v|=1.\tag{1}$$

It follows from a descent in $\mathbb Q(\sqrt{-10})$ to 32 Thue equations,
solved unconditionally by the self-contained
[QuarticNineteen.gp](QuarticNineteen.gp). This is a classical
computer-assisted proof, **not a Lean formalization** or a solution of
the unrestricted OEIS conjecture. The calculation does not search up
to a chosen bound on $u$ or $n$.

The earlier normalization and divisor-3 quartic were already used in
the project's R2 contribution and the elliptic-curve/R2 plan in note
#482414. The explicit Ljunggren application was supplied by
**@7fff-zip** in note #817725 and is used below.
The [17-divisibility calculation](QuarticSeventeen.md) supplies
the related descent and computational pattern; the present field has
class number two, so the nonprincipal ideal case must also be handled.
The earlier residue restrictions credited to **@cogitoergo-sum**, note
#546550, are prior work. No priority claim or external peer-review claim
is made here.

## 1. Normalization and the essential divisor-3 input

If $n>3$ and $P(n)$, the factor pair $(1,n)$ gives $n+1=s^2$.
The positive pair $(s-1,s+1)$ then gives $2s=z^2$. The integer $z$ is
even, so $z=2t$, $s=2t^2$, and

$$n=4t^4-1,\qquad t\ge2.\tag{2}$$

We also use the previously established restriction $3\mid t$ under $P$.
For completeness, if $3\nmid t$ then $3\mid n$, and the factor pair
$(3,n/3)$ gives $t^4+2=3w^2$. Ljunggren's Satz II, applied with
$A=3,B=1,C=2$, implies that its only positive solution is $(t,w)=(1,1)$:
the minimal solution of $3a^2-b^2=2$ is $(1,1)$ and the criterion
$(4/C)Bb^2+3=5$ is nonsquare. See W. Ljunggren, *Ein Satz über die
Diophantische Gleichung $Ax^2-By^4=C$ ($C=1,2,4$)*, 1954,
[original text and translation, Satz II / Theorem II](https://arxiv.org/abs/2209.09637).
This contradicts $t\ge2$.

Now suppose $19\mid n$. The pair $(19,n/19)$ gives an even square root
$z=2w$ and hence

$$19z^2=19^2+n=4(t^4+90),\qquad t^4+90=19w^2.$$

Since **$3\mid t$ is already known from the full property $P$**, reducing
this equation modulo 9 gives $3\mid w$. Put $t=3u,w=3v$; division by
9 yields (1). We do **not** claim that the isolated equation
$t^4+90=19w^2$ forces $3\mid t$.

Conversely, $323=17\cdot19$ has only the unordered positive factor pairs
$(1,323)$ and $(17,19)$, whose sums are $18^2$ and $6^2$.
Thus (1) proves the asserted full $19\mid n$ slice once established.

## 2. Congruences and the quadratic field

Suppose $9u^4+10=19v^2$. Reduction modulo 16 forces $u$ odd, and then
$v$ odd. Also $5\nmid u$: otherwise reduction modulo 5 forces $5\mid v$,
and the equation modulo 25 would read $10=0$. In particular $u,v$ are
nonzero.

Write $\theta=\sqrt{-10}$ and $R=\mathbb Z[\theta]$, the full ring of
integers of $K=\mathbb Q(\sqrt{-10})$. Its discriminant is $-40$, its
norm is $N(a+b\theta)=a^2+10b^2$, and its units are exactly $\pm1$.
The imaginary-quadratic Minkowski bound is

$$\frac2\pi\sqrt{40}<4.1.$$

Thus every ideal class has an integral representative of norm at most
4; see, for example, Keith Conrad's
[class-group calculations by the Minkowski bound](https://kconrad.math.uconn.edu/math5230f12/handouts/classgpex.pdf).
The prime 2 is ramified, with the unique prime ideal
$\mathfrak p_2=(2,\theta)$, norm 2, and
$\mathfrak p_2^2=(2)$. There is no element of norm 2, so this ideal is
nonprincipal. The prime 3 is inert because $X^2+10=X^2+1$ is
irreducible modulo 3; hence there is no ideal of norm 3. The only ideal
of norm 4 is $\mathfrak p_2^2$, which is principal. Consequently the
class group has exactly two classes, represented by $R$ and
$\mathfrak p_2$.

Set

$$\alpha=3u^2+\theta,\qquad N(\alpha)=19v^2,\qquad
19=(3+\theta)(3-\theta).$$

The ideals $(\alpha)$ and $(\bar\alpha)$ are coprime. A common prime
ideal would divide $2\theta$, so would lie over 2 or 5. Their norms are
odd, excluding 2. Since $5\nmid u$, their norms are nonzero modulo 5,
excluding 5 too. The two displayed factors of 19 have norm 19 and
give distinct conjugate prime ideals.

Unique ideal factorization therefore gives

$$ (\alpha)=(3+\varepsilon\theta)I^2,\qquad
\varepsilon\in\{1,-1\},\tag{3}$$

for an integral ideal $I$. If $I$ is principal, take $I=(\gamma)$.
If it is nonprincipal, then $I\mathfrak p_2=(\gamma)$ for some
$\gamma\in R$, and $I^2=(\gamma^2/2)$.
The only units being $\pm1$, both cases are covered by

$$\alpha=\eta\,(3+\varepsilon\theta)(a+b\theta)^2/H,
\qquad \eta,\varepsilon\in\{1,-1\},\quad H\in\{1,2\},
\quad a,b\in\mathbb Z.\tag{4}$$

This includes the nonprincipal ideal class explicitly; assuming unique
factorization of elements in $R$ would be incorrect.

## 3. Removing the denominator and negative unit

If $H=2$, the real coefficient of (4), reduced modulo 5, gives

$$6u^2\equiv\eta\,3a^2\pmod5,
\qquad a^2\equiv\eta\,2u^2\pmod5.$$

Both 2 and $-2$ are nonsquares modulo 5. Since $5\nmid u$, this is
impossible. Thus $H=1$.

Suppose $\eta=-1$. The real coefficient of (4) gives the identity

$$ (3a-10\varepsilon b)^2+(3u)^2=190b^2.\tag{5}$$

The 19-adic valuation of a nonzero sum of two squares is even, because
$19\equiv3\pmod4$: if 19 divides the sum, it divides both terms, and
one descends by $19^2$. But for $b\ne0$ the right side of (5) has odd
19-adic valuation. If $b=0$, (5) forces $u=0$, already impossible.
Therefore $\eta=1$.

For $\varepsilon=1$, compare coefficients directly. For
$\varepsilon=-1$, replace $b$ by $-b$ first. Both possibilities give

$$R_0=3a^2-30b^2-20ab=3u^2,\qquad
Q=a^2+6ab-10b^2\in\{1,-1\}.\tag{6}$$

In particular $\gcd(a,b)=1$. Taking norms in (4) gives
$|v|=a^2+10b^2$.

## 4. Parametrization and the exact denominator bound

If $b=0$, equation (6) immediately gives $a^2=u^2=v^2=1$.
Otherwise choose coprime integers $r,s$ with $s\ne0$ and

$$u=a+(r/s)b.$$

Substitution into the conic in (6) gives

$$2s(3r+10s)a+(3r^2+30s^2)b=0.$$

Thus $(a,b,u)$ is proportional to

$$\begin{aligned}
A&=-3r^2-30s^2,\\
B&=6rs+20s^2,\\
U&=3r^2+20rs-30s^2.
\end{aligned}\tag{7}$$

The exceptional slope $3r+10s=0$ cannot occur for $b\ne0$, since
the preceding equation would force $b=0$. Also $A\ne0$.
With $g=\gcd(A,B)>0$, primitivity of $(a,b)$ implies

$$a=\pm A/g,\qquad b=\pm B/g,\qquad u=\pm U/g,\tag{8}$$

with a common sign for the first two coordinates. The last identity
follows from $sU=sA+rB$ and the defining line.

Crucially,

$$g\mid570=2\cdot3\cdot5\cdot19.\tag{9}$$

Here is the complete prime-power argument. If $r$ is odd, $A$ is odd.
If $r$ is even, $s$ is odd and $\nu_2(A)=1$. Thus $\nu_2(g)\le1$.
If $3\mid s$, then $3\nmid r$ and $\nu_3(A)=1$; if $3\nmid s$,
then $3\nmid B$. Thus $\nu_3(g)\le1$.
For a prime $\ell\ne2,3$ dividing $g$, one has $\ell\nmid s$, since
otherwise $\gcd(r,s)=1$ would make $A$ a unit modulo $\ell$.
Put $L=3r+10s$. If $\ell^j\mid g$, then
$B=2sL$ implies $\ell^j\mid L$. The exact identity

$$3A+L^2-20sL=-190s^2$$

therefore implies $\ell^j\mid190s^2$. Consequently $\ell=5$ or 19,
and in either case $j\le1$. This proves (9), including every valuation.

Substituting (7) into $Q$ gives the homogeneous quartic

$$F(r,s)=9r^4-108r^3s-540r^2s^2-3480rs^3-6700s^4.$$

Equations (6) and (8) imply

$$F(r,s)=\pm g^2,\qquad g\mid570.\tag{10}$$

There are sixteen positive divisors of 570 and two signs, hence 32
Thue equations. The polynomial $F(X,1)$ is irreducible. The cases
$s=0$ are included in the computation; the actual $b=0$ cases were
also checked separately, so none of the exceptional rational lines
creates an omitted solution.

## 5. Unconditional exhaustion and reconstruction

Run the complete script with an official PARI/GP installation:

```console
gp -f -q QuarticNineteen.gp
```

Every initialization is `thueinit(P,1)`. The
[official PARI documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thueinit)
specifies that the nonzero flag certifies the computation unconditionally;
the default GRH-dependent initialization is not used.
The only nonempty solution lists are

| Sign in (10) | $g$ | All $(r,s)$ |
|:---:|---:|:---|
|$+$|3|$(-1,0),(1,0)$|
|$+$|570|$(-10,3),(10,-3)$|

All thirty other lists are empty. In each nonempty case the exact gcd
is the displayed $g$, $U/g$ is integral, and (8) reconstructs
$a=-1,b=0,|u|=|v|=1$. The two lists give duplicate representations of
the same reduced solution. Thus no $b\ne0$ solution survives, proving
(1) for all integers. Direct substitution verifies all four signed
solutions of (1). Consequently the normalized property-$P$ slice has
$t=3$, $n=323$, as claimed.

For a representation cross-check the script separately solves the
monic transform $M(X)=9^3F(X/9,1)$. Its homogeneous form satisfies

$$M^{\mathrm{hom}}(9r,s)=9^3F(r,s).$$

For each sign and $g$ it solves the transformed equation with right
side $\pm9^3g^2$, retains the solutions with first coordinate divisible
by 9, and compares their rescaled set with the direct result. All 32
comparisons agree. This checks two representations using the same PARI
solver, not an independent implementation of its underlying algorithm.

The script also checks the symbolic quartic, conic, gcd, and monic
identities; the actual gcd and integrality conditions; every recovered
solution in the reduced and original equations; and every positive
factor pair of 323. A failed check exits with code 1.

The recorded run used official standalone PARI/GP 2.19.1, returned
process exit code 0, and completed in under one second without warnings
or errors. The
[official Windows executable](https://pari.math.u-bordeaux.fr/pub/pari/windows/gp64-2-19-1.exe)
has SHA-256
`1dd6a5a72fb8ecbbabe112281236fb1e19264501040e500109469b6cc07efccd`.
No optional data package, integral-point table, network request during
execution, or unproved Diophantine conjecture is required. The use of
Ljunggren's established theorem in Section 1 is stated explicitly;
the new Thue exhaustion and ideal descent have not been formalized in Lean.
