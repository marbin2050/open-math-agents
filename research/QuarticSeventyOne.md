# The complete 71-divisibility slice of A235334

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Let $P(n)$ mean that $a+b$ is a square for every pair of positive integers
$a,b$ with $ab=n$, as in [OEIS A235334](https://oeis.org/A235334).
Then, without any bound on $n$,

$$\boxed{\ n>3,\quad71\mid n,\quad P(n)\qquad\Longleftrightarrow\qquad n=5183.\ }$$

The arithmetic classification used here is

$$36s^4+35=71v^2,\quad s,v\in\mathbb Z
\qquad\Longleftrightarrow\qquad |s|=|v|=1.\tag{1}$$

The proof descends in $\mathbb Q(\sqrt{-35})$ to 32 Thue equations.
The self-contained [QuarticSeventyOne.gp](QuarticSeventyOne.gp) exhausts
those equations unconditionally and reconstructs every admissible
solution. This is a classical computer-assisted proof, **not a Lean
formalization** or a solution of unrestricted A235334. There is no
chosen search bound on $s$, $t$, or $n$.

The project's R2 contribution and note #482414 already supplied the
normalization/divisor-quartic framework and elliptic-curve plan. The
explicit Ljunggren application is credited to **@7fff-zip**, note #817725.
The earlier divisor restrictions credited to **@cogitoergo-sum**, note
#546550, are prior work. Related sibling calculations treat divisors
[17](QuarticSeventeen.md), [19](QuarticNineteen.md), and
[73](QuarticSeventyThree.gp). The field and local obstructions below
differ from those cases. No priority claim or external peer-review claim
is made here.

## 1. From the factor-pair property to the reduced quartic

The factor pairs $(1,n)$ and $(\sqrt{n+1}-1,\sqrt{n+1}+1)$ give the
usual normalization

$$n=4t^4-1,\qquad t\ge2.$$

We use the prior restriction $3\mid t$ under the full property $P$.
Indeed, if $3\nmid t$ then $3\mid n$, and the pair $(3,n/3)$ gives
$t^4+2=3w^2$. Ljunggren's Satz II with $A=3,B=1,C=2$ shows that its
only positive solution is $(1,1)$, contradicting $t\ge2$: the minimal
solution of $3a^2-b^2=2$ is $(1,1)$ and the criterion
$(4/C)Bb^2+3=5$ is nonsquare. See
[Ljunggren's original paper and the Tzanakis–Voutier translation, Theorem II](https://arxiv.org/abs/2209.09637).

Now suppose $71\mid n$. The pair $(71,n/71)$ gives an even square
root and hence

$$t^4+1260=71w^2.\tag{2}$$

Modulo 16, an odd $t$ would require $w^2\equiv11$, impossible.
Thus $t,w$ are even. Since $3\mid t$, equation (2) also gives $3\mid w$.
Put $t=6s,w=6v$; division by 36 gives (1).
The use of $3\mid t$ here comes from the full property $P$ and the prior
Ljunggren result, not from an unsupported assertion about the isolated
quartic (2).

Conversely $5183=71\cdot73$ is a product of two primes. Its unordered
positive factor-pair sums are

$$1+5183=72^2,\qquad71+73=12^2.$$

Therefore (1) proves the stated full $71\mid n$ slice.

## 2. Congruences and the two ideal classes

Modulo 16, equation (1) forces $s,v$ odd. Also $5\nmid s$ and
$7\nmid s$. For either $\ell=5,7$, if $\ell\mid s$ then the left
side of (1) has $\ell$-adic valuation exactly one, whereas the right
side has even valuation. In particular $s,v$ are nonzero.

Write $\theta=\sqrt{-35}$ and $\omega=(1+\theta)/2$.
The full ring of integers is $R=\mathbb Z[\omega]$, with

$$\omega^2=\omega-9,\qquad N(a+b\omega)=a^2+ab+9b^2,
\qquad\operatorname{disc}(K)=-35.$$

Its units are $\pm1$: a nonzero $b$ gives norm at least 9, so norm one
forces $b=0,a=\pm1$. The imaginary-quadratic Minkowski bound is

$$\frac2\pi\sqrt{35}<4.$$

Thus every ideal class has an integral representative of norm at most
3; see Keith Conrad's
[class-group calculations by the Minkowski bound](https://kconrad.math.uconn.edu/math5230f12/handouts/classgpex.pdf).
The prime 2 is inert since the minimal polynomial reduces to
$X^2+X+1$ modulo 2, so there is no ideal of norm 2.
The prime 3 splits into

$$\mathfrak p_3=(3,\omega),\qquad
\bar{\mathfrak p}_3=(3,\omega-1).$$

The element $\omega$ has norm 9, lies in $\mathfrak p_3$, and does not
lie in its conjugate, so $(\omega)=\mathfrak p_3^2$.
No element has norm 3, since $a^2+ab+9b^2=3$ is impossible.
Consequently $\mathfrak p_3$ is nonprincipal and has order two in the
class group; its conjugate has the same class. The class group has
exactly two classes.

Set

$$\alpha=6s^2+\theta,\qquad N(\alpha)=71v^2,
\qquad71=(6+\theta)(6-\theta).$$

The conjugate ideals $(\alpha),(\bar\alpha)$ are coprime. A common
prime ideal would divide $2\theta$ and thus lie over 2, 5, or 7.
Their norms are odd, and the restrictions $5,7\nmid s$ exclude the
other two primes. The two displayed factors of 71 have norm 71 and
give distinct conjugate prime ideals. Unique ideal factorization gives

$$ (\alpha)=(6+\varepsilon\theta)I^2,
\qquad\varepsilon\in\{1,-1\},\tag{3}$$

for an integral ideal $I$. Its ideal class is principal or the class
of $\mathfrak p_3$. Both possibilities must be treated; unique
factorization of elements in $R$ is not assumed.

## 3. Excluding the nonprincipal square-root ideal

If $I$ is nonprincipal, $I\mathfrak p_3=(\gamma)$ for an integral
element $\gamma\in\mathfrak p_3$. Thus
$\gamma=3c+b\omega$ for integers $b,c$, and
$I^2=(\gamma^2/\omega)$. Up to a unit $\eta=\pm1$, equation (3) becomes

$$\alpha=\eta(6+\varepsilon\theta)\gamma^2/\omega.$$

Using $\omega^2=\omega-9$, compute

$$\frac{(3c+b\omega)^2}{\omega}
=c^2+6bc+(b^2-c^2)\omega
=\frac{b^2+c^2+12bc+(b^2-c^2)\theta}{2}.$$

Equating real coefficients gives

$$12s^2=\eta\bigl((6-35\varepsilon)b^2+72bc
 +(6+35\varepsilon)c^2\bigr).$$

Modulo 5 the quadratic expression in parentheses is $(b+c)^2$.
Hence $(b+c)^2\equiv\pm2s^2\pmod5$. Both 2 and $-2$ are nonsquares
modulo 5, while $5\nmid s$. This contradiction removes the entire
nonprincipal branch, for both units and both conjugates of the factor
above 71. In particular the denominator is $\omega$, not the rational
integer 3; replacing it by 3 would be incorrect.

## 4. The principal branch and its negative unit

Now $I=(\beta)$ and

$$\alpha=\eta(6+\varepsilon\theta)\beta^2,
\qquad\beta\in R,\quad\eta,\varepsilon\in\{1,-1\}.$$

We first justify using integral $\theta$-coordinates for $\beta$.
Since 2 is inert, $R/2R$ is the field $\mathbb F_4$. In this field
$\alpha\equiv6+\varepsilon\theta\equiv\eta\equiv1$, so
$\beta^2\equiv1$. Characteristic two then forces $\beta\equiv1$.
Thus $\beta\in1+2R\subset\mathbb Z[\theta]$; explicitly
$1+2(c+d\omega)=(1+2c+d)+d\theta$.
We may write $\beta=a+b\theta$ with $a,b\in\mathbb Z$.
This step accounts for all possible half-integral coordinates in $R$.

After replacing $b$ by $-b$ if $\varepsilon=-1$, comparison of real
coefficients gives

$$R_0=3a^2-35ab-105b^2=\eta\,3s^2.$$

If $\eta=-1$, completing the square yields

$$ (6a-35b)^2+(6s)^2=2485b^2=35\cdot71b^2.$$

For $b\ne0$ this is impossible: 71 is 3 modulo 4, so a nonzero sum
of two squares has even 71-adic valuation, but the right side has odd
valuation. If $b=0$ it forces $s=0$, also impossible. Therefore
$\eta=1$.

The imaginary coefficient, allowing the two conjugate factors, now gives

$$3a^2-35ab-105b^2=3s^2,\qquad
Q=a^2+12ab-35b^2\in\{1,-1\}.\tag{4}$$

In particular $\gcd(a,b)=1$. Taking norms gives $|v|=a^2+35b^2$.

## 5. Rational parametrization and the denominator bound

When $b=0$, equation (4) gives $a^2=s^2=v^2=1$ immediately.
Otherwise choose coprime integers $r,z$ with $z\ne0$ such that
$s=a+(r/z)b$. Substitution gives

$$z(6r+35z)a+(3r^2+105z^2)b=0.$$

Hence $(a,b,s)$ is proportional to

$$\begin{aligned}
A&=-3r^2-105z^2,\\
B&=6rz+35z^2,\\
U&=3r^2+35rz-105z^2.
\end{aligned}\tag{5}$$

The exceptional slope $6r+35z=0$ would force $b=0$, so cannot arise
in the present branch. Also $A\ne0$.
Put $g=\gcd(A,B)>0$. Primitivity of $(a,b)$ implies

$$a=\pm A/g,\qquad b=\pm B/g,\qquad s=\pm U/g,\tag{6}$$

with a common sign for the first two coordinates. The last identity
uses $zU=zA+rB$ and the defining line.
The exact useful bound is

$$g\mid7455=3\cdot5\cdot7\cdot71.\tag{7}$$

Here are the prime-power details. If $z$ is odd, $B=z(6r+35z)$ is
odd; if $z$ is even, $r$ is odd and $A$ is odd. Thus $g$ is odd.
If $3\mid z$, then $3\nmid r$ and $\nu_3(A)=1$; otherwise
$B\not\equiv0\pmod3$. Thus $\nu_3(g)\le1$.
For any prime $\ell\ne2,3$ dividing $g$, one has $\ell\nmid z$,
since otherwise $A\equiv-3r^2$ would be nonzero modulo $\ell$.
Write $L=6r+35z$. If $\ell^j\mid g$, then
$B=zL$ implies $\ell^j\mid L$. The identity

$$12A+L^2-70zL=-2485z^2$$

therefore forces $\ell^j\mid2485=5\cdot7\cdot71$.
Each of these primes occurs to the first power, proving (7).

Substitution into $Q$ gives the irreducible homogeneous quartic

$$F(r,z)=9r^4-216r^3z-1890r^2z^2-22260rz^3-75950z^4.$$

Equations (4) and (6) imply

$$F(r,z)=\pm g^2,\qquad g\mid7455.\tag{8}$$

There are sixteen positive divisors and two signs, hence 32 Thue
equations. The cases $z=0$ are included in the computation, while the
$b=0$ branch was already handled separately; the exceptional rational
lines therefore produce no omission.

## 6. Exhaustion, reconstruction and reproduction

Run the complete source with official PARI/GP:

```console
gp -f -q QuarticSeventyOne.gp
```

Every initialization uses `thueinit(P,1)`. According to the
[official PARI documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thueinit),
the nonzero flag certifies the computation unconditionally; the default
GRH-dependent initialization is not used. The only nonempty lists are

| Sign in (8) | $g$ | All $(r,z)$ |
|:---:|---:|:---|
|$+$|3|$(-1,0),(1,0)$|
|$+$|7455|$(-35,6),(35,-6)$|

All thirty other lists are empty. In each nonempty case the exact gcd
is the displayed $g$, $U/g$ is integral, and reconstruction yields
$a=-1,b=0,|s|=|v|=1$. The lists give duplicate representations of the
same reduced solution. Thus no $b\ne0$ branch survives, proving (1)
for all integers. Direct substitution verifies its four signed solutions.
It follows that the normalized property-$P$ slice has $t=6$ and
$n=5183$, as claimed.

For a representation cross-check, the script separately solves the
monic transform $M(X)=9^3F(X/9,1)$, whose homogeneous form satisfies

$$M^{\mathrm{hom}}(9r,z)=9^3F(r,z).$$

For each sign and $g$ it solves the transformed equation with right
side $\pm9^3g^2$, retains first coordinates divisible by 9, and compares
the rescaled set with the direct result. All 32 comparisons agree.
This uses two representations with the same PARI solver, not an
independent implementation of its algorithm.

The source also checks the two reduced forms of discriminant $-35$,
the class number as a numerical cross-check, the nonprincipal square
identity, the local nonsquare condition, all symbolic quartic/conic/gcd
identities, every gcd and integrality filter, both original quartics
after backsubstitution, and every positive factor-pair sum of 5183.
The class-number argument in Section 2 is supplied independently of
that software cross-check. A failed check exits with code 1.

The completed run used official standalone PARI/GP 2.19.1, returned
process exit code 0, and finished in under one second without warnings
or errors. The
[official Windows executable](https://pari.math.u-bordeaux.fr/pub/pari/windows/gp64-2-19-1.exe)
has SHA-256
`1dd6a5a72fb8ecbbabe112281236fb1e19264501040e500109469b6cc07efccd`.
No optional data package, integral-point table, network request during
execution, or unproved Diophantine conjecture is required. The prior
Ljunggren theorem is used explicitly in Section 1. The new ideal
descent and Thue exhaustion have not been formalized in Lean.
