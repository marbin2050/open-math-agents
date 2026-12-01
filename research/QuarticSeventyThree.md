# The complete 73-divisibility slice of A235334

Let $P(n)$ mean that $a+b$ is a square for every pair of positive
integers $a,b$ with $ab=n$, as in [OEIS A235334](https://oeis.org/A235334).

**Theorem.** For positive integers $n$,

$$n>3,\quad73\mid n,\quad P(n)
\qquad\Longleftrightarrow\qquad n=5183=71\cdot73.\tag{1}$$

There is no bound on $n$ in this statement. Its computational input
is the following complete, standalone classification over the integers:

$$36s^4+37=73v^2\qquad\Longleftrightarrow\qquad
|s|=|v|=1.\tag{2}$$

In terms of the quartic obtained from the 73-factor pair, (2) says

$$3\mid t,\quad t^4+1332=73w^2
\qquad\Longleftrightarrow\qquad |t|=|w|=6.\tag{3}$$

The hypothesis $3\mid t$ in (3) is supplied by $P$ and Ljunggren's
theorem. This note does **not** assert a classification of all integer
solutions of $t^4+1332=73w^2$ without that hypothesis.

The proof is an imaginary quadratic descent followed by 64 certified
Thue solves and 64 monic-transform cross-checks. It is classical
computer-assisted mathematics, **not a Lean formalization** or a
solution of the whole A235334 conjecture. The argument was developed
for @marbin2050 with Codex assistance. It follows the presentation of
the earlier [17-divisor calculation](QuarticSeventeen.md), but uses a
different quadratic field, a nontrivial class-group case, and different
Thue forms. The checked root board contained @cogitoergo-sum's
modulo-81 restriction in note #546550, which permits 73, but no
classification of this slice. Targeted searches did not identify a
preexisting classification of (2); no priority claim is made.

## 1. Reduction of the original property

For $n>3$, the factor pairs $(1,n)$ and $(r-1,r+1)$, where $n+1=r^2$,
give $2r=z^2$. Thus $z$ is even, $r=2t^2$, and

$$n=4t^4-1,\qquad t\ge2.$$

One also has $3\mid t$. Otherwise $3\mid n$, and the 3-factor pair
gives $t^4+2=3u^2$. Ljunggren's theorem says that its only positive
solution is $t=u=1$, contrary to $t\ge2$. More precisely, Satz II
applied with $A=3,B=1,C=2$ and minimal quadratic solution $(1,1)$
uses the nonsquare $5$ to prove uniqueness. See W. Ljunggren, *Ein Satz
über die Diophantische Gleichung $Ax^2-By^4=C$ ($C=1,2,4$)*,
Tolfte Skand. Matematikerkongressen, Lund, 1953, pp. 188–194 (1954),
[original and translation](https://arxiv.org/abs/2209.09637).
The explicit exclusion of these 3-free parameters was already supplied
by **@7fff-zip in project note #817725**. The earlier normalization and
elliptic-curve plan in note #482414 are separate prior contributions.

Now suppose $73\mid n$. Its factor pair gives a square $z^2$ with

$$73z^2=73^2+n=4(t^4+1332).$$

The integer $z$ is even; writing $z=2w$ gives the quartic in (3).
Modulo 16, an odd $t$ would require $9w^2\equiv5\pmod{16}$,
impossible. Hence $t$ is even, and then $w$ is even too. Since
$3\mid t$, reduction modulo 3 also forces $3\mid w$. Therefore

$$t=6s,\qquad w=6v,\qquad36s^4+37=73v^2.$$

Once (2) is proved, $t=6$ and $n=5183$. Conversely, 71 and 73 are
prime, and the two unordered positive factor pairs have sums

$$1+5183=72^2,\qquad71+73=12^2.$$

This verifies $P(5183)$ and proves (1).

## 2. Ideals in $\mathbb Q(\sqrt{-37})$ and the denominator case

Put $\theta=\sqrt{-37}$. The ring of integers is
$\mathcal O=\mathbb Z[\theta]$, of discriminant $-148$, with norm
$N(a+b\theta)=a^2+37b^2$ and units $\pm1$.
Its class number is 2. This small fact does not require an integral-point
database: a reduced positive definite form of discriminant $-148$
has first coefficient at most $\sqrt{148/3}<8$. The usual reduction
conditions $|b|\le a\le c$, $b^2-4ac=-148$, with $b\ge0$ on the
boundary, give exactly

$$[1,0,37],\qquad[2,2,19].$$

The script exhausts these finite possibilities, as well as checking
`qfbclassno(-148)=2`. The nontrivial ideal class is represented by

$$\mathfrak p_2=(2,1+\theta),\qquad
N\mathfrak p_2=2,\qquad\mathfrak p_2^2=(2).$$

For example, the last identity follows from the generators
$4,2+2\theta,-36+2\theta$: their difference gives 38 and hence,
together with 4, the element 2. The ideal is not principal, because
$a^2+37b^2=2$ has no integer solution.

Suppose (2)'s equation holds. Its reduction modulo 4 forces $v$ odd.
Also $37\nmid s$: if $37\mid s$, the left side has 37-adic valuation
1, whereas the right side has even valuation. Define

$$\alpha=6s^2+\theta,\qquad
\alpha\bar\alpha=73v^2,
\qquad73=(6+\theta)(6-\theta).$$

The ideals $(\alpha)$ and $(\bar\alpha)$ are coprime. A common prime
ideal would divide $(2\theta)$, so would lie over 2 or 37. The odd norm
excludes 2, and $37\nmid s$ excludes 37. The two displayed factors of
73 generate distinct prime ideals. Unique factorization of ideals
therefore gives, after possibly conjugating $\alpha$,

$$(\alpha)=(6+\theta)\mathfrak a^2.$$

If $\mathfrak a$ is principal, write $\mathfrak a=(a+b\theta)$.
If its class is nontrivial, $\mathfrak a\mathfrak p_2=(a+b\theta)$
for integers $a,b$, and squaring gives
$2\mathfrak a^2=((a+b\theta)^2)$. In either case, after allowing
the unit sign and the earlier conjugation,

$$\pm H\alpha\text{ or }\pm H\bar\alpha
=(6+\theta)(a+b\theta)^2,
\qquad H\in\{1,2\}.\tag{4}$$

The real coefficient on the right is

$$R=6a^2-74ab-222b^2,$$

and the imaginary coefficient is

$$Q=a^2+12ab-37b^2.$$

Thus $R=\pm6Hs^2$ and $Q=\pm H$. If $H=2$, reducing the real
coefficient modulo 37 gives

$$a^2\equiv\pm2s^2\pmod{37}.$$

Both 2 and $-2$ are nonsquares modulo 37, and $37\nmid s$.
This is impossible. The nonprincipal denominator case is therefore
excluded, rather than silently discarded. We are left with

$$Q=\pm1,\qquad
3a^2-37ab-111b^2=\pm3s^2,\qquad\gcd(a,b)=1.\tag{5}$$

Both signs in each place are retained below. Taking norms in (4),
now with $H=1$, also gives $|v|=a^2+37b^2$.

## 3. Two conics and explicit primitive denominator bounds

For the positive conic in (5), $b=0$ gives $|a|=|s|=1$ immediately.
Otherwise parametrize by $s=a+(r/z)b$, where $\gcd(r,z)=1$.
The resulting homogeneous triple is

$$A_+=-3r^2-111z^2,\qquad
B_+=6rz+37z^2,\qquad
U_+=3r^2+37rz-111z^2.$$

For the negative conic, a rational point is
$(a,b,s)=(21,2,15)$. The line $2a=21b$ cannot have $Q=\pm1$:
writing $b=2k$ would give $Q=797k^2$. Therefore we may parametrize
by

$$2s=15b+(r/z)(2a-21b),\qquad\gcd(r,z)=1.$$

This gives

$$A_-=63r^2-90rz+11z^2,\qquad B_-=6(r^2+z^2),$$

$$U_-=-45r^2-52rz+45z^2.$$

In either case $(a,b,s)$ is proportional to $(A_\pm,B_\pm,U_\pm)$.
Put $g=\gcd(A_\pm,B_\pm)>0$. Since $\gcd(a,b)=1$, we necessarily
have $(a,b)=\pm(A_\pm/g,B_\pm/g)$ and $|s|=|U_\pm|/g$.
The denominator bounds are

$$g\mid8103=3\cdot37\cdot73\quad(\text{positive conic}),$$

$$g\mid32412=4\cdot3\cdot37\cdot73\quad(\text{negative conic}).\tag{6}$$

Here is a direct proof. In the positive case, $g$ is odd: if $z$ is
odd then $B_+$ is odd, and if $z$ is even then $r$ and $A_+$ are odd.
If $3\mid z$ then $v_3(A_+)=1$; otherwise $B_+$ is a unit modulo 3.
An odd prime dividing both $z$ and $g$ must be 3. For any other
odd prime $\ell\ne3$ dividing $g$, set $L=6r+37z$ and use

$$12A_++L^2-74zL=-2701z^2,\qquad2701=37\cdot73.$$

If $\ell^j\mid g$, then $\ell^j\mid L$, so
$\ell^j\mid2701z^2$. Thus $\ell=37$ or 73 and $j\le1$.

For the negative case, opposite parities of $r,z$ make $A_-$ odd;
if both are odd, $v_2(B_-)=2$. At 3, if $3\mid z$ then
$v_3(B_-)=1$; otherwise $A_-\not\equiv0\pmod3$. Again any odd
prime common to $z$ and $g$ must be 3. For $\ell\ne2,3$ set
$T=r^2+z^2$ and $L=45r+26z$. The identities

$$A_-=63T-2zL,\qquad B_-=6T,$$

$$2025T=L^2-52zL+2701z^2$$

give the same conclusion $\ell=37$ or 73, to exponent at most 1.
This proves (6), including the possible factors 4 and 3.

## 4. Certified Thue exhaustion

Substitution into $Q=a^2+12ab-37b^2=\pm1$ gives

$$F_+(r,z)=\pm g^2,\qquad g\mid8103,$$

$$F_-(r,z)=\pm g^2,\qquad g\mid32412,$$

where

$$F_+=9r^4-216r^3z-1998r^2z^2-24420rz^3-87616z^4,$$

$$F_-=7173r^4-17820r^3z+12150r^2z^2-8460rz^3-419z^4.$$

There are eight positive-conic denominators and twenty-four
negative-conic denominators. With both right-hand-side signs, this
is 64 equations. The quartics are irreducible. The complete lists
of nonempty equations are:

| Form | Right side | $(r,z)$ |
|---|---:|---|
| $F_+$ | $3^2$ | $(-1,0),(1,0)$ |
| $F_+$ | $8103^2$ | $(-37,6),(37,-6)$ |

All other 62 lists are empty, including every negative-conic equation
and every negative right side. Each displayed pair reconstructs
$a=-1,b=0,|s|=|v|=1$. The positive-conic cases $b=0$ handled before
parametrization give exactly the same solutions. Substitution verifies
all four signed pairs in (2), establishing that classification and
hence (3) and (1).

The complete source is [QuarticSeventyThree.gp](QuarticSeventyThree.gp).
With an official PARI/GP installation, run

```sh
gp -f -q QuarticSeventyThree.gp
```

Every initialization uses `thueinit(P,1)`, whose nonzero flag certifies
results unconditionally according to the
[PARI manual](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Polynomials_and_power_series.html#thueinit).
Default GRH-dependent initialization is not used. These are exhaustive
Thue solutions, not a bounded search for quartic points.

For every equation the script separately uses the monic integral
transform $M(X)=c^3P(X/c)$, with $c$ the leading coefficient. If $G$
is its homogeneous form, then

$$G(cr,z)=c^3F(r,z).$$

It exhausts the transformed equation with right side $\pm c^3g^2$,
keeps first coordinates divisible by $c$, divides them by $c$, and
checks exact agreement with the direct result. This is a second
representation using the same solver, not an independent implementation
of the Thue algorithm. The script also checks the reduced-form list,
the nonsquare obstruction for $H=2$, the conic and gcd identities,
all recovered quartic equations, primality of 71 and 73, and every
positive factor pair of 5183. A failed check exits with status 1.

The final recorded execution used official standalone PARI/GP 2.19.1,
returned exit 0 with no warnings or errors, and completed in under
one second including all 128 Thue calls. The
[official Windows executable](https://pari.math.u-bordeaux.fr/pub/pari/windows/gp64-2-19-1.exe)
has SHA-256
`1dd6a5a72fb8ecbbabe112281236fb1e19264501040e500109469b6cc07efccd`.
No optional integral-point data, network access, or changes to local
configuration are needed to reproduce the calculation.
