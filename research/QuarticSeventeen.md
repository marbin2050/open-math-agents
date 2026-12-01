# The complete 17-divisibility slice of A235334

Let $P(n)$ mean that $a+b$ is a square for every pair of positive integers
$a,b$ with $ab=n$, as in [OEIS A235334](https://oeis.org/A235334).
The following is an unrestricted slice, with no bound on $n$:

$$n>3,\quad 17\mid n,\quad P(n)\qquad\Longleftrightarrow\qquad n=323.$$

The arithmetic classification used here is

$$t^4+72=17w^2,\quad t,w\in\mathbb Z
\qquad\Longleftrightarrow\qquad |t|=|w|=3.\tag{1}$$

This note gives an elementary descent to sixteen Thue equations and an
unconditional, reproducible PARI/GP exhaustion of those equations. It is
a classical computer-assisted proof, **not a Lean formalization** and
not a solution of the unrestricted A235334 conjecture. The calculation
does not search up to a chosen bound on $t$.

The argument was developed for @marbin2050 with Codex assistance. Earlier
root-board note #482414 reduced the divisors 3 and 7 to similar quartics;
@cogitoergo-sum's note #546550 supplied modulo-81 restrictions allowing
17 as a divisor. The earlier [7-divisor Thue calculation](QuarticSevenThue.md)
is related prior work and supplies the computational presentation pattern.
The present calculation uses different forms and an imaginary quadratic
descent. A check of the root board and targeted literature searches did
not identify a previous classification of (1); no priority claim follows
from that search.

## From the factor-pair property to the quartic

For completeness, normalization needs only two factor pairs. The pair
$(1,n)$ gives $n+1=s^2$. Since $n>3$, the positive pair $(s-1,s+1)$
then gives $2s=z^2$. The integer $z$ is even, so $z=2t$, $s=2t^2$,
and

$$n=4t^4-1,\qquad t\ge2.$$

If $17\mid n$, the pair $(17,n/17)$ gives

$$17z^2=17^2+n=4(t^4+72).$$

Again $z$ is even, and (1) follows after writing $z=2w$.
Consequently $t=3$ and $n=323$. Conversely $323=17\cdot19$;
its unordered positive factor pairs have sums

$$1+323=18^2,\qquad 17+19=6^2.$$

Thus it satisfies $P$.

The usual elliptic-curve map from (1) is

$$X=17t^2,\qquad Y=289tw,\qquad Y^2=X^3+20808X.$$

PARI gives minimal model $[0,0,0,20808,0]$ and conductor $665856$.
This exceeds the conductor 500000 scope of the standard
[Cremona tables](https://johncremona.github.io/ecdata/).
No assertion of exhaustive integral points on this curve is needed below.

## A descent in the norm-Euclidean ring $\mathbb Z[\sqrt{-2}]$

Reducing (1) modulo 3 forces $3\mid t$ and $3\mid w$. Put
$t=3u$, $w=3v$. Then

$$9u^4+8=17v^2.\tag{2}$$

Modulo 16, $u$ must be odd, and then $v$ is odd too. In
$R=\mathbb Z[\sqrt{-2}]$, with norm $N(a+b\sqrt{-2})=a^2+2b^2$,

$$\alpha=3u^2+2\sqrt{-2},\qquad
\alpha\bar\alpha=17v^2,
\qquad 17=(3+2\sqrt{-2})(3-2\sqrt{-2}).$$

This ring is norm-Euclidean: rounding both rational coefficients of a
quotient leaves a remainder with relative norm at most
$1/4+2/4=3/4<1$. Hence it is a unique factorization domain, with units
$\pm1$. The factors $\alpha,\bar\alpha$ are coprime: a common prime
would divide $4\sqrt{-2}$, whose norm is 32, whereas their norms are
odd. Similarly the two displayed factors of 17 are coprime primes.
Unique factorization therefore gives, after possibly conjugating and
changing the sign of $\alpha$,

$$\pm\alpha\text{ or }\pm\bar\alpha
=(3+2\sqrt{-2})(a+b\sqrt{-2})^2,\qquad a,b\in\mathbb Z.$$

Write

$$Q=a^2+3ab-2b^2,\qquad R_0=3a^2-8ab-6b^2.$$

The imaginary coefficient is $2Q=\pm2$, and the real coefficient is
$R_0=\pm3u^2$. In particular $3\mid ab$. Modulo 3,
$Q\equiv a^2+b^2$, which cannot be $-1$ when $3\mid ab$.
It follows that

$$Q=1,\qquad R_0=3u^2\text{ or }R_0=-3u^2,
\qquad \gcd(a,b)=1.\tag{3}$$

Also $a^2+2b^2=|v|$, by taking norms.

## Rational parametrization and the finite list of Thue equations

For the positive conic $R_0=3u^2$, the cases $b=0$ give
$a^2=u^2=1$ immediately. Otherwise write
$u=a+(r/s)b$ with coprime integers $r,s$. Substitution gives the
homogeneous parametrization

$$A_+=-3r^2-6s^2,\quad
B_+=6rs+8s^2,\quad
U_+=3r^2+8rs-6s^2.$$

The triple $(a,b,u)$ is proportional to $(A_+,B_+,U_+)$.
For the negative conic $R_0=-3u^2$, the point $(a,b,u)=(3,1,1)$
is rational. The exceptional line $a=3b$ would give
$Q=16b^2=1$, impossible over the integers. Thus write
$u=b+(r/s)(a-3b)$, again with $\gcd(r,s)=1$, to obtain

$$A_-=9r^2-6rs-s^2,\quad
B_-=3r^2+3s^2,\quad
U_-=-3r^2-10rs+3s^2.$$

In either case put $g=\gcd(A_\pm,B_\pm)>0$. Primitivity in (3)
implies

$$a=\pm A_\pm/g,\qquad b=\pm B_\pm/g,
\qquad u=\pm U_\pm/g,$$

with a common sign for the first two entries. Crucially,

$$g\mid102=2\cdot3\cdot17.\tag{4}$$

Here are details of this small denominator bound. At 2, the positive
pair has odd $A_+$ unless $r$ is even and $s$ odd, in which case
$v_2(A_+)=1$. For the negative pair, $A_-$ is odd if the parities
differ, and $A_-\equiv2\pmod4$ if both are odd. At 3, if $3\mid s$
then $v_3(A_+)=1$ and $v_3(B_-)=1$; if $3\nmid s$, then
$3\nmid B_+$ and $3\nmid A_-$. Now let $\ell\ne2,3$ divide $g$.
It cannot divide $s$, since $\gcd(r,s)=1$. In the positive case set
$L=3r+4s$ and use

$$3A_++L^2-8sL=-34s^2.$$

In the negative case put $T=r^2+s^2$, $L=3r+5s$ and use

$$A_-=9T-2sL,\qquad B_-=3T,
\qquad 9T=L^2-10sL+34s^2.$$

If $\ell^j\mid g$, these identities imply $\ell^j\mid34s^2$.
Therefore $\ell=17$ and $j\le1$, proving (4).

On substituting either parametrization into $Q$, equation (3) becomes

$$F_+(r,s)=g^2\quad\text{or}\quad F_-(r,s)=g^2,\qquad g\mid102,$$

where

$$F_+=9r^4-54r^3s-108r^2s^2-300rs^3-236s^4,$$

$$F_-=144r^4-162r^3s+54r^2s^2-42rs^3-26s^4.$$

This is the promised exhaustive finite reduction. Both dehomogenized
quartics are irreducible. The cases $s=0$ are included in the computation;
the separately handled positive-conic cases $b=0$ already give (1).

## Exhaustion and reconstruction

The complete source is [QuarticSeventeen.gp](QuarticSeventeen.gp).
With an official PARI/GP installation, run

```sh
gp -f -q QuarticSeventeen.gp
```

Every initialization uses `thueinit(P,1)`. According to the
[PARI manual](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thueinit),
this flag certifies the computation unconditionally; the default
GRH-dependent initialization is not used. All integer solutions of the
sixteen displayed equations are returned. The nonempty lists are exactly:

| Form | $g$ | $(r,s)$ |
|---|---:|---|
| $F_+$ | 3 | $(-1,0),(1,0)$ |
| $F_+$ | 102 | $(-4,3),(4,-3)$ |
| $F_-$ | 102 | $(-7,-6),(7,6)$ |

All thirteen other lists are empty. The two positive-form lists
reconstruct $a=-1,b=0,|u|=|v|=1$, and hence $|t|=|w|=3$.
The negative-form list is inadmissible: it has $(A_-,B_-)=(153,255)$
and $\gcd(A_-,B_-)=51$, not 102. Equivalently, division by the proposed
$g=102$ does not give integral $a,b,u$. This proves (1), including
all sign choices. Direct substitution verifies the four resulting
signed solutions.

For a representation cross-check, the script also solves the monic
transforms $M(X)=c^3P(X/c)$, where $c$ is the leading coefficient.
Its homogeneous form obeys

$$M^{\rm hom}(cr,s)=c^3F(r,s).$$

For each of the sixteen equations it exhausts the transformed equation
with right side $c^3g^2$, retains solutions whose first coordinate is
divisible by $c$, and checks exact agreement with the direct list. This
uses the same PARI solver, not an independent implementation of its
algorithm. The script additionally checks symbolic form and conic
identities, all recovered solutions in (2) and (1), and all positive
factor pairs of 323. A failed check exits with status 1.

The recorded run used official standalone PARI/GP 2.19.1 and returned
exit 0 with no warnings or errors in 1.800 seconds, including the monic
cross-checks. The
[official Windows executable](https://pari.math.u-bordeaux.fr/pub/pari/windows/gp64-2-19-1.exe)
has SHA-256
`1dd6a5a72fb8ecbbabe112281236fb1e19264501040e500109469b6cc07efccd`.
The calculation requires no integral-point table, optional data package,
network access, or unproved Diophantine conjecture.
