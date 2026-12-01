# A235334 with a fixed odd cofactor outside the powers of two

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Write $P(n)$ for the assertion that $a+b$ is a square whenever $a,b$ are
positive integers with $ab=n$. This is the defining property in
[OEIS A235334](https://oeis.org/A235334)
([primary repository record](https://github.com/oeis/oeisdata/blob/main/seq/A235/A235334.seq)),
introduced by Michel Lagneau in 2014. Its conjectured characterization for
$n>3$ concerns products of twin primes.

Put

$$S=2^e,\qquad t=uS,\qquad e\ge1,\quad u\ge1\text{ odd},\qquad
A=2t^2-1,\quad B=2t^2+1.$$

**Fixed-cofactor theorem.** If $P(AB)$ and

$$t>2^{39}u^{32},\tag{1}$$

then both $A$ and $B$ are prime. Therefore, for any fixed odd $u$, a
failure of the twin-prime characterization in this family must have
$2^e\le2^{39}u^{31}$.

**Two complete transverse families.** For $u=3$ and for $u=9$, and for
**every** $e\ge1$,

$$
P(4u^4 2^{4e}-1)\quad\Longleftrightarrow\quad
2u^2 2^{2e}-1\text{ and }2u^2 2^{2e}+1\text{ are prime}.\tag{2}
$$

These are complete characterizations on two infinite parameter families,
not an assertion that either family contains infinitely many twin-prime
pairs. The assertion for unrestricted odd $u$, and the whole OEIS
conjecture, remain open. Exponent zero is outside the stated families.

The method adapts the earlier [fixed ternary-cofactor argument](QuarticThreeCofactor.md),
including its elementary gap estimates, while using a different local
valuation and parity obstruction. The preceding
[inert-support upper-factor result](QuarticInertUpper.md) supplies an
already Lean-checked ingredient, restated and proved below in the special
form needed here. The earlier normalization and residue work, including
the [R2 contribution](https://github.com/lefttosolve2/open-math-agents/pull/116707)
and @cogitoergo-sum's project note #546550 credited in the
[ternary-divisor note](QuarticTernaryDivisors.md), is prior work.
No priority claim or external peer-review claim is made.
The new fixed-cofactor proof and finite closure here are classical
mathematics plus an exact Python certificate, **not a Lean formalization**.

## 1. The upper factor

First suppose $P(AB)$ and take any positive $D\mid B$, with $B=DQ$.
The two complementary factor pairs give integers $z,w$ with

$$z^2=D+AQ,\qquad w^2=Q+AD,\qquad
z^2+w^2=2t^2(D+Q).$$

Since $D,Q$ are odd, $4S^2\mid z^2+w^2$. A sum of two squares divisible
by 4 has both terms even; iterating this elementary observation gives
$2S\mid z,w$. Consequently

$$Dz^2=D^2+4t^4-1\quad\Longrightarrow\quad
D^2\equiv1\pmod{4S^2}.\tag{3}$$

In particular $D>1$ implies $D>2S$, because the interval
$1<D\le2S$ contains no possible square congruent to 1 modulo $4S^2$.

If $B$ is composite, take a least prime divisor $p$ with $p^2\le B$.
Write $p^2=1+4S^2k$, $k\ge1$. Then $2k\le u^2$, and oddness of $u$
makes this strict. Reducing the exact identity

$$u^2(p^2-1)=2k(B-1)$$

modulo $p$ shows that $p\mid u^2-2k$. Hence

$$2S<p\le u^2-2k\le u^2-2.\tag{4}$$

Thus $S\ge u^2$ forces $B$ prime. Condition (1) implies this inequality.

For $u=3,9$ there is a stronger fact: $B$ is prime under $P$ at every
positive exponent. Indeed $t$ has only prime factors 2 and 3.
The preceding sum of two squares is divisible by $4t^2$; divisibility
by 3 forces both summands divisible by 3, since squares modulo 3 are
0 and 1. Repeated descent at 2 and 3 yields $2t\mid z,w$, so (3)
holds with $S$ replaced by $t$. A composite $B$ would then have a prime
divisor $p>2t$ with $p^2\le2t^2+1$, an impossibility.
This is the special case of `QuarticInertUpper.upper_prime` used in
the finite closure.

## 2. A hypothetical small divisor of the lower factor

Assume $S>4u$, $P(AB)$, and that $A$ is composite. Take its least prime
divisor $d$ and write $dq=A$, so $d^2\le A$. Since $t$ is even,
$A\equiv7\pmod8$ is not a square, and $q>d$.
Property $P$ provides positive integers $x>y$ satisfying

$$x^2=d+Bq,\qquad y^2=q+Bd,\qquad dq=2t^2-1.\tag{5}$$

The useful exact identities are

$$\begin{aligned}
dx^2&=d^2+4t^4-1,\\
dy^2&=(d^2-1)+2t^2(d^2+1),\\
x^2-y^2&=2t^2(q-d).
\end{aligned}\tag{6}$$

Choose $\sigma\in\{1,-1\}$ with $d\equiv\sigma\pmod4$, and put
$h=\nu_2(d-\sigma)\ge2$. This depth is finite since $d>1$.
Because $d<2uS<S^2/2$ and $S\ge8$, we have
$0<d-\sigma<S^2$, and hence $h<2e$.
Exactly one of $d-1,d+1$ has valuation one, so
$\nu_2(d^2-1)=h+1$. The first identity of (6) now forces $h+1$ even:

$$h=2a-1,\qquad a\ge2,\qquad
g=2^a,\quad H=2^{2a-1}=g^2/2,\qquad
d=cH+\sigma,\quad c>0\text{ odd}.\tag{7}$$

Both $x$ and $y$ have valuation $a$. For $y$ use the second identity
in (6), whose second term has valuation $2e+2>h+1$.
Since $dq\equiv-1\pmod4$, we have $\nu_2(q-d)=1$. Thus

$$\nu_2((x+y)(x-y))=2e+2.$$

For two distinct positive odd integers, one of their sum and difference
has valuation one, and the other has valuation at least two. Applied
to $x/g,y/g$, this shows that $x+y,x-y$ have valuations
$a+1$ and $2e+1-a$. In particular $a\le e-1$, and one of them satisfies

$$x\mathbin{\pm}y=\frac{2S^2}{g}\,m,
\qquad m>0\text{ odd}.\tag{8}$$

Here both possible signs give a positive quantity since $x>y$.

For the finite certificate there is also a helpful residue condition.
Divide the first identity in (6) by $g^2$, writing $X=x/g$ odd:

$$dX^2=\sigma c+2^{2a-2}c^2+2^{4e+2-2a}u^4.$$

Reduce modulo 8, using $d\equiv\sigma$ and $X^2\equiv1$:

$$c\equiv\begin{cases}5\pmod8,&a=2,\\1\pmod8,&a\ge3.
\end{cases}\tag{9}$$

The last term vanishes modulo 8 because $a\le e-1$.

## 3. Uniform coefficient and approximation bounds

The following archimedean estimates are the same elementary estimates
as in the earlier ternary-cofactor argument, with the normalization
$g^2=2H$ retained explicitly. From (5),

$$\begin{aligned}
(x+y)^2&\le2(x^2+y^2)=4(t^2+1)(d+q)\\
&\le8(t^2+1)q<\frac{16t^2(t^2+1)}d.
\end{aligned}$$

Together with (8), $m\ge1$, this gives

$$d<4g^2u^4(1+t^{-2})=8Hu^4(1+t^{-2}).\tag{10}$$

Here $H\ge8$ and $t\ge8$. Equations (7) and (10) imply the convenient
loose bounds

$$1\le c\le10u^4,\qquad d\le11u^4H,\qquad H<2d.\tag{11}$$

For instance $c<8u^4(1+1/64)+1/8<10u^4$;
also $d\ge H-1\ge7H/8$, proving the last bound.
Define $K=u^2g/\sqrt d$. The same sum estimate gives

$$K<2u^2,\qquad 0<m<4u^2.\tag{12}$$

Indeed $g^2/d\le16/7$, while
$m^2<4u^4(g^2/d)(1+t^{-2})\le(65/7)u^4<16u^4$.

For a quantitative approximation write

$$x=\frac{2t^2}{\sqrt d}(1+\delta),\qquad
0\le\delta\le\frac1{4t^2}.\tag{13}$$

This follows from $(1+\delta)^2=1+(d^2-1)/(4t^4)$,
$d^2\le2t^2-1$, and $\sqrt{1+z}\le1+z/2$.
Also

$$\frac{y^2}{x^2}\le\frac1B+\frac{d^2}A
\le\frac{d^2+1}{t^2},\qquad \frac yx\le\frac{d+1}t.\tag{14}$$

Substituting (13) into (8) gives
$m=K(1+\delta)(1\pm y/x)$. Consequently

$$|m-K|\le K\bigl(\delta+(1+\delta)y/x\bigr)
\le\frac{8u^2d}{t}.\tag{15}$$

For the final inequality use $\delta\le d/(4t)$,
$1+\delta\le5/4$, $d+1\le2d$, and $K<2u^2$.
It follows from (12) and (15) that

$$|m^2d-2u^4H|=d|m-K|(m+K)
\le\frac{48u^4d^2}{t}.\tag{16}$$

The integer inside the absolute value is nonzero: its vanishing would
give $dm^2=(u^2g)^2$, impossible for a prime $d$ by parity of the
$d$-adic valuation. Therefore

$$t\le48u^4d^2.\tag{17}$$

There is a second, crucial nonzero integer: **$m^2c-2u^4$ is odd**, since
$m,c$ are odd. Thus the potentially troublesome square leading coefficient
cannot cause a resonance. Using

$$H(m^2c-2u^4)=(m^2d-2u^4H)-\sigma m^2$$

and (11), (12), (16), we obtain

$$1\le|m^2c-2u^4|
\le\frac{528u^8d}{t}+\frac{16u^4}{H}.\tag{18}$$

## 4. Closing the size cases

If $H\le32u^4$, then (11) gives $d\le352u^8$, and (17) gives

$$t\le48\cdot352^2u^{20}
=5,947,392u^{20}<2^{39}u^{32}.\tag{19}$$

Otherwise $H>32u^4$, and (18) implies
$d>t/(1056u^8)$. Define the positive powers of two

$$v=2^{\max(e-h,0)},\qquad w=2^{\max(h-e,0)}.$$

Then $\min(v,w)=1$, $Sw=vH$, and $tw=uvH$.
From $d\le11u^4H$ and $d>t/(1056u^8)$ we get
$v<11616u^{11}w$. From $H<2d<4t$ we get $w<4uv$.
Since at least one of $v,w$ equals one,

$$v\le11616u^{11},\qquad w\le4u.\tag{20}$$

The exact small norm used in the ternary argument still applies:

$$d\mid2u^2v^2-c^2w^2.\tag{21}$$

Indeed $d\mid2u^2S^2-1$ and $cH=d-\sigma$ imply
$c^2H^2\equiv1\pmod d$; multiply the first congruence by $c^2w^2$
and substitute $Sw=vH$. The integer in (21) is nonzero, because the
valuation at 2 of $2u^2v^2$ is odd, whereas that of $c^2w^2$ is even.
It follows from (11) and (20) that

$$\begin{aligned}
d&\le|2u^2v^2-c^2w^2|\\
&\le\max(2u^2v^2,c^2w^2)\\
&\le\max(2\cdot11616^2u^{24},1600u^{10})
=2\cdot11616^2u^{24}.
\end{aligned}$$

Hence

$$t<1056u^8d
\le284,975,235,072u^{32}<2^{39}u^{32}.\tag{22}$$

Equations (19) and (22) contradict (1). Thus $A$ is prime.
Condition (1) also implies $S>4u$ and $S\ge u^2$, so the upper-factor
argument applies. This proves the fixed-cofactor theorem.

## 5. Exact finite closure for $u=3$ and $u=9$

The standard-library program [QuarticTwoCofactor.py](QuarticTwoCofactor.py)
generates all positive exponents with $u2^e\le2^{39}u^{32}$ by repeated
integer doubling. The last exponents are exactly 88 for $u=3$ and 137
for $u=9$. No rounded logarithm determines an endpoint.

For $S\le4u$, there are just eight small cases. The program trial-factors
both $A$ and $B$, enumerates every positive divisor of $AB$, and directly
tests the sums for the factor pairs by `math.isqrt`. The property holds
precisely at $(u,e)=(3,1),(3,3),(9,2)$ **among these eight cases**. Both
factors are prime in those three cases. For the other five cases it
prints a concrete nonsquare factor-pair sum:

| $u$ | $e$ | $a$ | $b$ | Nonsquare $a+b$ |
|---:|---:|---:|---:|---:|
|3|2|7|11,849|11,856|
|9|1|11|38,173|38,184|
|9|3|7|15,356,489|15,356,496|
|9|4|67|25,670,549|25,670,616|
|9|5|19|1,448,359,397|1,448,359,416|

For every remaining finite exponent, $S>4u$. A hypothetical composite
$A$ under $P$ must have its least prime factor among

$$\begin{gathered}
2\le a\le e-1,\quad H=2^{2a-1},\quad d=cH\pm1,
\quad1<d\le\lfloor\sqrt A\rfloor,\\
1\le c\le\min\!\left(10u^4,
\left\lfloor\frac{\lfloor\sqrt A\rfloor+1}{H}\right\rfloor\right),\\
c\equiv5\pmod8\ (a=2),\qquad c\equiv1\pmod8\ (a\ge3).
\end{gathered}\tag{23}$$

The program tests $A\bmod d$. For each divisor surviving that test,
it sets $q=A/d$ and checks both numbers in (5) for being squares.
No divisor passes either square test in the recorded run, and in
particular none passes both. The program deliberately does **not**
require the candidates to be prime or least divisors: the larger list
still contains every possible least prime factor and preserves exhaustiveness.
No primality oracle is used on the large integers.

| $u$ | Last exponent | Candidate-divisor tests | Divisors surviving $d\mid A$ | First square test passed | Second square test passed |
|---:|---:|---:|---:|---:|---:|
|3|88|329,301|23|0|0|
|9|137|63,665,454|46|0|0|

From a directory containing the program, run

```console
python QuarticTwoCofactor.py
```

The full recorded run returned exit code 0 and `SUCCESS` in 23.699 seconds.
All operations use unbounded integers; square tests and all candidate
cutoffs use exact integer square roots. An unresolved candidate raises
`RuntimeError`, and all guards remain active under `python -O`.
Timings are machine dependent. This is a finite exhaustive certificate
for the stated necessary divisor conditions, not a factorization of
every large $A$ or a bounded search presented as an unrestricted proof.

For these two cofactors $B$ is already prime under $P$ at every exponent
by Section 1. The finite certificate proves the forward implication of
(2) below the threshold; the fixed-cofactor theorem proves it above.
Conversely, if $A,B$ are prime, they are distinct twin primes. The only
positive factor pairs of $AB$, up to reversal, are $(1,AB)$ and $(A,B)$,
whose sums are

$$1+AB=4t^4=(2t^2)^2,\qquad A+B=4t^2=(2t)^2.$$

Thus $P(AB)$ holds. This completes both implications of (2) for every
positive exponent in the two stated families.

The earlier seven ternary-cofactor families fix the part outside 3 to
one of seven values. The two families here instead allow an unbounded
2-part and fix the odd part to 3 or 9. Consequently their unrestricted
exponent ranges are not contained in that earlier finite list of
cofactors. No conclusion for arbitrary odd cofactors without the
explicit effective cutoff, or for the whole original conjecture, is claimed.
