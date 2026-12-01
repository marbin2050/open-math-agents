# The prime 127 never divides an entry of A235334

Let $P(n)$ mean that $a+b$ is a square for every pair of positive
integers $a,b$ with $ab=n$, as in [OEIS A235334](https://oeis.org/A235334).

**Theorem.** If $n>3$ and $P(n)$, then $127\nmid n$.

This settles an entire divisibility slice, without a bound on $n$.
The standalone Diophantine input is

$$36r^4+7=127v^2\quad\text{has no solutions }r,v\in\mathbb Z.\tag{1}$$

Equivalently, the equation

$$t^4+4032=127w^2\tag{2}$$

has no integer solution with $3\mid t$. This hypothesis is essential:
$(t,w)=(8,8)$ satisfies (2). The theorem uses $P$ and Ljunggren's
classical result to obtain $3\mid t$ before applying (1).

The proof below reduces (1) to sixteen quartic Thue equations, all
exhausted unconditionally by PARI/GP, with sixteen monic-transform
cross-checks. It is classical computer-assisted mathematics, **not a
Lean formalization** or a proof of the whole A235334 conjecture.
The argument was developed for @marbin2050 with Codex assistance. The
presentation and small computational helpers follow the earlier
[17-divisor calculation](QuarticSeventeen.md); the quadratic field,
conic, local exclusions, and quartic form here are different. The
checked root board and targeted searches did not identify a previous
classification of this 127-divisibility slice; no priority claim is made.

## 1. Why the catalog slice reduces to (1)

For $n>3$, the factor pairs $(1,n)$ and $(s-1,s+1)$, where $n+1=s^2$,
give $2s=z^2$. Thus $z$ is even, $s=2t^2$, and

$$n=4t^4-1,\qquad t\ge2.$$

Moreover $3\mid t$. If not, $3\mid n$, and the 3-factor pair gives
$t^4+2=3u^2$. Ljunggren's Satz II proves that the only positive
solution is $t=u=1$, contrary to $t\ge2$: take $A=3,B=1,C=2$,
minimal quadratic solution $(1,1)$, and the nonsquare
$(4/C)B\cdot1^2+3=5$. The explicit exclusion of these 3-free
parameters was already supplied by **@7fff-zip in project note
#817725**. The earlier normalization and elliptic-curve plan in note
#482414 are separate prior contributions. See W. Ljunggren,
*Ein Satz über die Diophantische Gleichung $Ax^2-By^4=C$
($C=1,2,4$)*, Tolfte Skand. Matematikerkongressen, Lund, 1953,
pp. 188–194 (1954), [original and translation](https://arxiv.org/abs/2209.09637).

If $127\mid n$, its factor pair gives a square $z^2$ satisfying

$$127z^2=127^2+n=4(t^4+4032).$$

Hence $z=2w$ and (2) holds. We now derive the required divisibilities,
rather than assuming a substitution. Modulo 16, an odd $t$ would
give $w^2\equiv-1\pmod{16}$, impossible. Thus $t$ is even, and (2)
also gives $4\mid w$. Write $t=2u,w=4h$ and divide by 16:

$$u^4+252=127h^2.$$

If $u$ were odd, reduction modulo 16 would require
$h^2\equiv3\pmod{16}$. Therefore $u$ is even, and the same equation
then gives $h^2\equiv4\pmod{16}$, so $h$ is even. We have proved
$4\mid t$ and $8\mid w$. Since $3\mid t$, (2) modulo 3 also gives
$3\mid w$. Consequently

$$t=12r,\qquad w=24v.$$

Substitution into (2), followed by division by 576, gives (1).
Conversely, this substitution carries any solution of (1) to a
solution of (2) with $3\mid t$. Proving (1) therefore proves the theorem.

## 2. A norm factorization and the half-integral parameters

Put $\theta=\sqrt{-7}$. The ring of integers is

$$\mathcal O=\mathbb Z\left[\frac{1+\theta}{2}\right].$$

It is norm-Euclidean. In fact, for a quotient $x+y\theta$, choose an
integer $b$ nearest to $2y$, then an integer $a$ nearest to $x-b/2$.
The difference from $a+b(1+\theta)/2$ has real coefficient at most
$1/2$ in absolute value and imaginary coefficient at most $1/4$.
Its norm is at most

$$\frac14+7\cdot\frac1{16}=\frac{11}{16}<1.$$

Thus unique factorization applies; the only units are $\pm1$.
Suppose (1) holds and set

$$\alpha=6r^2+\theta,\qquad
\alpha\bar\alpha=127v^2,
\qquad127=(8+3\theta)(8-3\theta).$$

The equation forces $v$ odd. Also $7\nmid r$: otherwise its left side
has 7-adic valuation 1 and its right side has even valuation. A common
prime divisor of $\alpha$ and $\bar\alpha$ would divide $2\theta$,
so lie over 2 or 7. The odd norm excludes 2, and $7\nmid r$ excludes 7.
The two factors of 127 are distinct coprime primes. Unique
factorization gives, after allowing conjugation and the unit sign,

$$\pm\alpha\text{ or }\pm\bar\alpha
=(8+3\theta)\gamma^2,\qquad\gamma\in\mathcal O.\tag{3}$$

Write $\gamma=(a+b\theta)/2$, where $a,b\in\mathbb Z$ have the same
parity. Comparing the imaginary coefficient in (3) gives

$$3a^2+16ab-21b^2=\pm4.$$

If $a,b$ were both odd, the left side would be 6 modulo 8, whereas
the right side is 4 modulo 8. This excludes the half-integral case.
We may therefore write $\gamma=a+b\theta$ with integral $a,b$.
Comparing both coefficients now yields

$$Q=3a^2+16ab-21b^2=\pm1,$$

$$R=4a^2-21ab-28b^2=\pm3r^2.\tag{4}$$

Both signs are retained. The first equation implies $\gcd(a,b)=1$.

The positive real-sign conic is impossible. If $R=3r^2$, reduction
modulo 7 gives $4a^2\equiv3r^2$. Since 3 is a nonsquare modulo 7,
both $a$ and $r$ must be divisible by 7. But then $7\mid Q$,
contradicting $Q=\pm1$. Only

$$4a^2-21ab-28b^2=-3r^2\tag{5}$$

remains. This local argument discards the positive sign, rather than
assuming it is absent from the outset.

## 3. Parametrizing the remaining conic

Equation (5) has the rational point $(a,b,r)=(-1,1,1)$.
The line $a=-b$ cannot have $Q=\pm1$, because it gives $Q=-34b^2$.
Thus any putative solution in (4) has $a+b\ne0$, and we may write

$$r=b+(u/z)(a+b),\qquad\gcd(u,z)=1.$$

Substitution into (5) gives a proportional triple

$$A=-3u^2-6uz+25z^2,\qquad B=3u^2+4z^2,$$

$$U=-3u^2+29uz+4z^2.$$

These satisfy $4A^2-21AB-28B^2=-3U^2$ identically.
Let $g=\gcd(A,B)>0$. Primitivity of $(a,b)$ forces

$$(a,b)=\pm(A/g,B/g),\qquad |r|=|U|/g.$$

The necessary denominator bound is

$$g\mid2667=3\cdot7\cdot127.\tag{6}$$

To prove it, first $g$ is odd: if $u$ is odd then $B$ is odd;
if $u$ is even then $z$ is odd and $A$ is odd. At 3, either
$3\nmid z$ and $3\nmid B$, or $3\mid z$ and $v_3(B)=1$.
Any prime common to $z$ and $g$ must be 3, since $\gcd(u,z)=1$.
For an odd prime $\ell\ne3$ dividing $g$, put $L=6u-29z$ and use

$$A=-B-zL,\qquad
12B=L^2+58zL+889z^2,\qquad889=7\cdot127.$$

If $\ell^j\mid g$, the first identity gives $\ell^j\mid L$ and
the second gives $\ell^j\mid889z^2$. Thus $\ell=7$ or 127 and
$j\le1$, proving (6).

## 4. Sixteen exhaustive Thue equations, all empty

Define the irreducible homogeneous quartic

$$F(u,z)=306u^4+180u^3z-162u^2z^2+1284uz^3-3139z^4.$$

Direct expansion gives

$$3A^2+16AB-21B^2=-F(u,z).$$

Consequently (4) would give one of the sixteen equations

$$F(u,z)=\pm g^2,\qquad
g\in\{1,3,7,21,127,381,889,2667\}.\tag{7}$$

Certified PARI/GP solves return the empty list for **every** equation
in (7), even before restricting to primitive $(u,z)$ or checking
reconstruction. The conic's excluded line $a=-b$ was already dealt
with, so there is no omitted exceptional solution. This proves (1).

The complete source is [QuarticOneTwentySeven.gp](QuarticOneTwentySeven.gp).
With an official PARI/GP installation, run

```sh
gp -f -q QuarticOneTwentySeven.gp
```

Both initializations use `thueinit(P,1)`. According to the
[PARI manual](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thueinit),
the nonzero flag certifies results unconditionally. No default
GRH-dependent initialization or finite search bound on $r$ is used.

For each equation, the script also solves the monic integral
transform $M(X)=c^3P(X/c)$, where $c=306$. If $G$ is its homogeneous
form, then $G(cu,z)=c^3F(u,z)$. It solves the transformed equation
with right side $\pm c^3g^2$, retains first coordinates divisible by
$c$, divides them by $c$, and checks exact agreement with the direct
empty list. This is a second representation using the same solver,
not an independent implementation of its algorithm. The script also
checks the norm of $8+3\theta$, the half-integral residue obstruction,
the nonsquare 3 modulo 7, all displayed conic and gcd identities,
irreducibility, and the unrestricted example $(t,w)=(8,8)$.
A failed assertion exits with status 1.

The recorded execution used official standalone PARI/GP 2.19.1,
returned exit 0 with no warnings or errors, and completed in
0.082 seconds including all 32 Thue calls. The
[official Windows executable](https://pari.math.u-bordeaux.fr/pub/pari/windows/gp64-2-19-1.exe)
has SHA-256
`1dd6a5a72fb8ecbbabe112281236fb1e19264501040e500109469b6cc07efccd`.
No optional integral-point data, network access, or configuration
changes are needed during the calculation.
