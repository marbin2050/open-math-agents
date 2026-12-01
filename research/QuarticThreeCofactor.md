# A235334 with a fixed cofactor outside the powers of three

Write $P(n)$ for the assertion that $a+b$ is a square for every pair of
positive integers $a,b$ with $ab=n$. This is the defining property in
[OEIS A235334](https://oeis.org/A235334), introduced by Michel Lagneau in
2014. The conjecture concerns products of twin primes for $n>3$.

Put

$$t=u3^e,\qquad e\ge1,\quad u\ge1,\quad3\nmid u,
\qquad A=2t^2-1,\quad B=2t^2+1.$$

**Fixed-cofactor theorem.** If $P(AB)$ and

$$t>2^{31}u^{32},\tag{1}$$

then both $A$ and $B$ are prime. Consequently, for every fixed $u$, only
finitely many exponents can violate the twin-prime characterization;
every possible exception has $3^e\le2^{31}u^{31}$.

**Seven complete families.** The exact finite calculation below closes
all those exponents for

$$u\in\{1,2,4,5,7,8,10\}.$$

For each of these seven values, and **every** $e\ge1$,

$$P(4u^4 3^{4e}-1)\quad\Longleftrightarrow\quad
2u^2 3^{2e}-1\text{ and }2u^2 3^{2e}+1\text{ are prime}.\tag{2}$$

These are seven infinite parameter families, not a claim that infinitely
many parameters in any one family produce twin primes. Exponent zero is
outside the scope. Nor does (2) resolve A235334 for unrestricted $u$.
The proof and finite computation are classical mathematics, **not a Lean
formalization** of this theorem.

The argument was developed for @marbin2050 with Codex assistance. The
[earlier ternary-divisor note](QuarticTernaryDivisors.md) develops the
local valuation rule used below, and credits @cogitoergo-sum's earlier
modulo-81 restrictions in root-board note #546550. Those restrictions
and the original OEIS conjecture are prior work, not discoveries claimed
here. The proof below includes the local argument so that its use does
not depend on an external conjecture, integral-point table, or
squarefreeness assumption. No priority claim is made.

## 1. The local rule and primality of the upper factor

Set $S=3^e$, so $t=uS$ and $AB=4t^4-1$. If $D\mid AB$ is positive,
choose $\sigma\in\{1,-1\}$ with $D\equiv\sigma\pmod3$, and set
$h=\nu_3(D-\sigma)$. For $D=1$ the depth is infinite; otherwise it is
finite and positive. Suppose $h<4e$ and write $D=\sigma+c3^h$ with
$3\nmid c$. By $P(AB)$, some integer $z$ satisfies

$$z^2=D+AB/D,\qquad Dz^2=D^2+4t^4-1.$$

The right side has valuation $h$, because $D+\sigma$ is a unit modulo 3.
Thus $h$ is even. Dividing by $3^h$ and reducing modulo 3 gives

$$\sigma(z/3^{h/2})^2=2\sigma c\pmod3.$$

The square on the left is a unit, so $c\equiv2\pmod3$. We have proved

$$h<4e\quad\Longrightarrow\quad h\text{ even and }
(D-\sigma)/3^h\equiv2\pmod3.\tag{3}$$

Now take a prime $p\mid B$. It is odd and different from 3. If its depth
$h=\nu_3(p-\sigma)$ were less than $2e$, write
$p=\sigma+c3^h$. Since $A=-1+2u^2 3^{2e}$, the divisor $pA$ of $AB$
has sign $-\sigma$, the same depth $h$, and first coefficient $-c$.
Rule (3) would require both $c$ and $-c$ to be 2 modulo 3, a
contradiction. Hence $h\ge2e$, or $p\equiv\sigma\pmod{S^2}$.
Oddness strengthens this to $p\equiv\sigma\pmod{2S^2}$, whence

$$p\ge2S^2-1.\tag{4}$$

If $S>4u$, then $(2S^2-1)^2>2u^2S^2+1=B$. A composite $B$ would
have a prime factor at most $\sqrt B$, contradicting (4). Therefore

$$S>4u\quad\Longrightarrow\quad B\text{ is prime under }P(AB).\tag{5}$$

## 2. A small prime divisor of a composite lower factor

Assume $S>4u$, $P(AB)$, and that $A$ is composite. Take its least prime
factor $d$, and put $q=A/d$. Then

$$d^2\le A,\quad q>d,\quad d,q\text{ odd},\quad dq\equiv-1\pmod3.$$

The strict inequality follows because $A\equiv2\pmod3$ cannot be a square.
Applying $P$ to the factor pairs $(d,Bq)$ and $(q,Bd)$ gives positive even
integers $x>y$ with

$$x^2=d+Bq,\qquad y^2=q+Bd,\qquad dq=2t^2-1.\tag{6}$$

In particular,

$$dx^2=d^2+4t^4-1,\qquad x^2-y^2=2t^2(q-d).\tag{7}$$

Choose $\sigma=\pm1$ with $d\equiv\sigma\pmod3$. Since
$d<2t=2uS<S^2/2$ and $S\ge9$, we have $0<d-\sigma<S^2$.
Consequently $h=\nu_3(d-\sigma)<2e$. Rule (3) now gives

$$h=2a,\quad 1\le a\le e-1,\quad g=3^a,\quad
d=cg^2+\sigma,\quad c>0,\quad c\equiv2\pmod6.\tag{8}$$

Here $c$ is even because $d$ and $\sigma$ are odd. Both $x$ and $y$
have valuation $a$: this follows from (7), and from
$dy^2=(d^2-1)+2t^2(d^2+1)$ for $y$. Also $q-d$ is a unit modulo 3,
so $\nu_3(x^2-y^2)=2e$. Exactly one of $(x+y)/g$ and $(x-y)/g$ is
divisible by 3. Thus one of $x+y,x-y$ has the form

$$x\mathbin{\pm}y=\frac{2S^2}{g}\,m,\qquad m\in\mathbb Z_{>0}.\tag{9}$$

The factor 2 uses the evenness of $x,y$. The other factor has valuation
$a$, so (9) is an exact integer relation, not an approximation.

## 3. Uniform coefficient and approximation bounds

By (6) and Cauchy's elementary two-term inequality,

$$\begin{aligned}
(x+y)^2&\le2(x^2+y^2)
=4(t^2+1)(d+q)\\
&\le8(t^2+1)q<\frac{16t^2(t^2+1)}d.
\end{aligned}$$

Combining this with (9) gives

$$d<4g^2u^4(1+t^{-2}).\tag{10}$$

Since $g\ge3$, $t\ge3$, and $c=(d-\sigma)/g^2$, it follows that

$$2\le c\le6u^4,\qquad g^2<d\le7u^4g^2.\tag{11}$$

In particular (9) and the preceding sum bound imply

$$m<2u^2\frac g{\sqrt d}\sqrt{1+t^{-2}}<3u^2.\tag{12}$$

For the useful approximation, write

$$x=\frac{2t^2}{\sqrt d}(1+\delta),\qquad
0\le\delta\le\frac1{4t^2}.\tag{13}$$

Indeed, (7) gives $(1+\delta)^2=1+(d^2-1)/(4t^4)$;
$d^2\le2t^2-1$ and $\sqrt{1+z}\le1+z/2$ establish (13).
Moreover,

$$\frac{y^2}{x^2}\le\frac1B+\frac d q
=\frac1B+\frac{d^2}A\le\frac{d^2+1}{t^2},
\qquad \frac yx\le\frac{d+1}t.\tag{14}$$

Set $K=u^2g/\sqrt d\le u^2$. Equation (9), after substituting (13),
reads $m=K(1+\delta)(1\pm y/x)$. Therefore

$$|m-K|\le K\left(\delta+(1+\delta)y/x\right)
\le\frac{4u^2d}{t}.\tag{15}$$

For example, the last constant follows already from $t,d\ge1$:
$\delta\le d/(4t)$ and
$(1+\delta)(d+1)/t\le(5/2)d/t$, whose sum is below $4d/t$.
Using (12), (15), and $K\le u^2$ gives

$$|m^2d-u^4g^2|=d|m-K|(m+K)\le\frac{16u^4d^2}{t}.\tag{16}$$

The integer on the left is nonzero: otherwise the prime $d$ would have
odd valuation in the square $(u^2g)^2=m^2d$. Hence

$$t\le16u^4d^2.\tag{17}$$

A second nonzero integer is $m^2c-u^4$. Modulo 3 it is either 1 or
$-1$, because $c\equiv2$, $u^4\equiv1$, and $m^2\equiv0$ or 1.
Since $g^2(m^2c-u^4)=(m^2d-u^4g^2)-\sigma m^2$, equations (11),
(12), and (16) yield

$$1\le|m^2c-u^4|
\le\frac{112u^8d}{t}+\frac{9u^4}{g^2}.\tag{18}$$

## 4. Closing the two size cases

If $g^2\le18u^4$, (11) gives $d\le126u^8$, and (17) gives

$$t\le16\cdot126^2u^{20}=254016u^{20}<2^{31}u^{32}.\tag{19}$$

Suppose instead $g^2>18u^4$. Equation (18) implies
$d>t/(224u^8)$. Define the positive powers of three

$$v=3^{\max(e-h,0)},\qquad w=3^{\max(h-e,0)}.$$

Then $\min(v,w)=1$, $Sw=vg^2$, and $tw=uvg^2$. Combining the lower
bound for $d$ with $d\le7u^4g^2$ gives $v<1568u^{11}w$.
Also $g^2<d<2t$ gives $w<2uv$. Since one of $v,w$ is 1, these imply

$$v\le1568u^{11},\qquad w\le2u.\tag{20}$$

There is a useful exact small norm. From $d\mid2u^2S^2-1$ and
$(cg^2)^2=(d-\sigma)^2\equiv1\pmod d$, using $Sw=vg^2$, we obtain

$$d\mid2u^2v^2-c^2w^2.\tag{21}$$

For completeness, multiply $2u^2S^2\equiv1$ by $w^2$, substitute
$S^2w^2=v^2g^4$, and then multiply by $c^2$ to get (21).
Its right side is nonzero: equality would make $\sqrt2=cw/(uv)$ rational,
contradicting the elementary parity-of-2-adic-valuations proof of its
irrationality. Equations (11) and (20) therefore give

$$\begin{aligned}
d&\le|2u^2v^2-c^2w^2|\\
&\le\max(2u^2v^2,c^2w^2)\\
&\le\max(2\cdot1568^2u^{24},144u^{10})
=2\cdot1568^2u^{24}.
\end{aligned}$$

Consequently

$$t<224u^8d\le224\cdot2\cdot1568^2u^{32}
=1101463552u^{32}<2^{31}u^{32}.\tag{22}$$

Equations (19) and (22) contradict (1). Thus $A$ is prime. Condition
(1) also implies $S>4u$, so $B$ is prime by (5), proving the
fixed-cofactor theorem.

## 5. Closing every exponent for the seven small cofactors

The standard-library program [QuarticThreeCofactor.py](QuarticThreeCofactor.py)
does not factor or test primality of the large integers. For each of the
seven cofactors it generates exactly the positive exponents with
$u3^e\le2^{31}u^{32}$, using integer multiplication rather than logarithms.

If $S\le4u$, then $t\le4u^2\le400$. There are 15 such cases. The program
factors the small $A,B$ by trial division, generates all divisors of $AB$,
and checks $d+AB/d$ by exact integer square roots. The property is true
precisely for

$$ (u,e)=(1,1),(2,1),(4,2),(5,2),(7,1),(8,1)$$

among these tiny cases, and both factors are prime in each of them.
For each failed tiny case the program prints a specific nonsquare
factor-pair sum, as well as both exact factorizations.

For the remaining finite exponents, $S>4u$, and (5) already handles $B$.
If $A$ were composite under $P$, its least prime divisor would, by
(8) and (11), occur in this finite list:

$$\begin{gathered}
1\le a\le e-1,\qquad g^2=9^a,\qquad c\equiv2\pmod6,\\
2\le c\le\min\!\left(6u^4,
\left\lfloor\frac{\lfloor\sqrt A\rfloor+1}{g^2}\right\rfloor\right),
\qquad d=cg^2\pm1,\quad1<d\le\lfloor\sqrt A\rfloor.
\end{gathered}\tag{23}$$

The program tests $A\bmod d$. For every divisor that survives it puts
$q=A/d$ and checks both numbers in (6) for being squares. None passes
both tests. It deliberately does not require the enumerated $d$ to be
prime or the least divisor: including extra divisors preserves exhaustiveness.
Thus this is an exclusion certificate covering every hypothetical
composite-$A$ counterexample, not a probable-primality calculation.

| $u$ | Last exponent checked | Candidate-divisor tests | Divisors surviving $d\mid A$ | Both squares |
|---:|---:|---:|---:|---:|
| 1 | 19 | 162 | 2 | 0 |
| 2 | 39 | 10,518 | 27 | 0 |
| 4 | 58 | 364,310 | 37 | 0 |
| 5 | 64 | 1,076,630 | 27 | 0 |
| 7 | 74 | 5,511,090 | 23 | 0 |
| 8 | 78 | 10,470,954 | 42 | 0 |
| 10 | 84 | 29,473,486 | 41 | 0 |
| **Total** | | **46,907,150** | **199** | **0** |

Run with Python 3, without third-party packages:

```sh
python QuarticThreeCofactor.py
```

The recorded run exited 0 and printed `SUCCESS`, with all listed counts
matching the independent baseline supplied for review. Runtime was
17.913 seconds on the author's machine; timings vary. The source asserts
the last exponents, survivor counts, all 15 tiny equivalences, and the
absence of a surviving two-square candidate. Every operation uses exact
unbounded integers, including `math.isqrt` for square tests.

The finite calculation plus the fixed-cofactor theorem proves the forward
direction of (2) for every positive exponent, not merely a bounded prefix.
For the converse, if $A,B$ are prime, they are distinct twin primes and
the only positive factor pairs of $AB$ are $(1,AB),(A,B)$ and their
reversals. Their sums are

$$1+AB=4t^4=(2t^2)^2,\qquad A+B=4t^2=(2t)^2.$$

Thus $P(AB)$ holds. This completes the exact characterization on all
seven stated infinite families. No result for $e=0$, unrestricted
cofactors, or the whole catalog conjecture is inferred.
