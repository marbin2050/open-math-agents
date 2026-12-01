# Complete semiprime-endpoint classification for every positive jump

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Fix a positive integer $h$. We study positive integers $n$ satisfying

$$\varphi(n+h)=\varphi(n)+h,
\qquad \sigma(n+h)=\sigma(n)+h, \tag{1}$$

under the assumption that **at least one** of $n,n+h$ is a
semiprime, counting prime factors with multiplicity. Thus a square
of a prime is initially allowed. The theorem below completely
classifies this sector for every $h$, while leaving the sector
with at least three prime factors at both endpoints untouched.

## The theorem

**Theorem.** A solution of (1) with a semiprime endpoint exists at
$n$ if and only if there are integers $p,d,b$ such that

$$\begin{gathered}
0<d<b,\qquad d b=h,\\
p,\ p+d,\ p+b,\ p+d+b\quad\text{are all prime},\\
n=p(p+d+b),\qquad n+h=(p+d)(p+b). \tag{2}
\end{gathered}$$

These parameters are unique. Necessarily $p\ge3$ and both $d,b$
are even; consequently $4\mid h$. More precisely:

* If $4\nmid h$, this entire sector is empty.
* If $4\mid h$ but $3\nmid h$, every solution has $p=3$,
  $d\equiv b\pmod3$, and
  $$n\le\frac{3h}{2}+15.$$
  Every solution is obtained by the finite prime tests in (2) over
  the even factor pairs $d<b$ of $h$.
* If $12\mid h$, each even factor pair $d<b$ gives an admissible
  prime quartet. The theorem is still conditional on its four
  numbers being prime; no infinitude is proved unconditionally.

For $h=12$, the only even factor pair is $(2,6)$, recovering
exactly the usual prime-quadruplet classification
$n=p(p+8)$, $n+12=(p+2)(p+6)$.

## Provenance and distinction from previous results

The original A056777 question and its authors are recorded in
[OEIS](https://oeis.org/A056777). Choudhury and Wei,
[*Prime Quadruplets and Jump Conditions on Arithmetic Functions*](https://arxiv.org/html/2606.10331v4),
Theorem 2.2, prove the case $h=12$ when both endpoints are
squarefree semiprimes. Their §3 supplies the relevant invariant
$T(n)=\sigma(n)+\varphi(n)-2n$.

The project's existing
[R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA56777.comesFromPrimeQuadruple_of_a.R1.lean)
already proves `A056777Closure.excess_one_iff`,
`A056777Closure.excess_two_iff`, and the one-semiprime-endpoint
closure for $h=12$. It also credits prior Lean work in
[Kuberwastaken/c5-k4](https://github.com/Kuberwastaken/c5-k4).
We reuse that mathematical small-excess observation and give its
short proof below. The added scope is the exact all-$h$
classification, its exceptional least-prime-$3$ sector, and the
counting consequences. No priority claim is made for elementary
fixed-sum factorization or the sieve method.

Ford's [*Solutions of $\varphi(n)=\varphi(n+k)$ and
$\sigma(n)=\sigma(n+k)$*](https://ford126.web.illinois.edu/wwwpapers/phink.pdf)
concerns zero jumps of the individual functions. Those statements
should not be conflated with both positive jumps equal to $h$ in
(1). The focused sources and project notes checked here did not
provide the general-$h$ theorem (2); this is not a comprehensive
novelty determination.

## 1. Why one semiprime endpoint suffices

The invariant $T$ has the divisor expansion

$$T(N)=\sum_{\substack{e\mid N\\e>1}}
(1+\mu(e))\frac Ne, \tag{3}$$

whose summands are nonnegative. For $N=r^k$, a prime power,
$T(r)=0$, $T(r^2)=1$, and
$T(r^k)=1+r+\cdots+r^{k-2}\ge3$ if $k\ge3$.
If $N$ has two distinct prime divisors $r,s$, the term $e=rs$
in (3) is $2N/(rs)$. It is $2$ when $N=rs$, and at least $4$
otherwise. Hence, for positive $N$,

$$T(N)=1\iff N\text{ is a prime square},\qquad
T(N)=2\iff N\text{ is a squarefree semiprime}. \tag{4}$$

Equation (1) preserves $T$. If the given endpoint is a prime
square, (4) makes the other endpoint a prime square too. But
the totient defect $r^2-\varphi(r^2)=r$ is also preserved by
(1), forcing equal primes and then $h=0$. This is excluded.
Thus both endpoints are squarefree semiprimes.

## 2. Fixed sums give the rectangular quartet

Write their ordered prime factorizations as

$$n=pq,\quad p<q;\qquad n+h=rs,\quad r<s.$$

The totient formula and its jump give
$p+q=r+s$. Since $rs>pq$, the smaller root has moved inward:
$p<r<s<q$. For example, if $r\le p$, then $s\ge q$ and
the fixed-sum identity gives

$$rs-pq=-(p-r)(s-p)\le0,$$

a contradiction. Define $d=r-p$ and $b=s-p$. Then $0<d<b$,
$q=p+d+b$, and

$$h=rs-pq=(p+d)(p+b)-p(p+d+b)=db.$$

Conversely, (2) gives the product difference $h$ and the equality
of the two prime sums. The formulas

$$\varphi(uv)=uv-u-v+1,\qquad
\sigma(uv)=uv+u+v+1$$

for distinct primes then give both jumps. Unique factorization
of the two endpoints recovers $p,q,r,s$ and hence $d,b$ uniquely.
This also shows that distinct factor-pair families in (2) have no
overlap among the actual prime solutions.

The case $p=2$ is impossible. The other three primes would be
odd, while $p+q=r+s$ would equate an odd number with an even
number. Therefore all four primes are odd, and $d,b$ are even.

## 3. Admissibility and the finite exceptional sector

For fixed $0<d<b$, the four distinct offsets are
$\mathcal H_{d,b}=\{0,d,b,d+b\}$. A tuple is admissible if
these offsets do not fill all residue classes modulo any prime.
For even $d,b$ the modulo-two test passes. Modulo three it passes
if and only if $3\mid d$ or $3\mid b$: if neither is zero
modulo three, the four offsets occupy all three classes, whether
the two nonzero residues are equal or opposite. For every prime
$\ell\ge5$, four offsets cannot cover all $\ell$ classes.
Thus the rectangular quartet is admissible exactly when

$$2\mid d,\quad2\mid b,\quad3\mid db. \tag{5}$$

For clarity, without assuming evenness, a tuple with an odd $d$
or $b$ already fills both classes modulo two. Hence (5) is also
the complete admissibility criterion among positive $d<b$.

If $3\nmid h=db$, one member of a prime quartet is divisible
by three. Since $p$ is its smallest member, it must be $p=3$.
Avoiding divisibility by three in $p+d+b$ then requires
$d\equiv b\pmod3$. This reduces everything to finitely many
explicit prime tests. Because $d,b\ge2$,

$$(d-2)(b-2)\ge0
\quad\Longrightarrow\quad d+b\le h/2+2,$$

giving the stated bound $n=3(3+d+b)\le3h/2+15$.
This is a finite **classification**, not just a finite search cutoff.

The exceptional case is real, rather than a disposable boundary:

| $h$ | $(d,b)$ | $n$ | $n+h$ | four primes |
|---:|---:|---:|---:|---|
| 16 | $(2,8)$ | 39 | 55 | $3,5,11,13$ |
| 28 | $(2,14)$ | 57 | 85 | $3,5,17,19$ |
| 40 | $(4,10)$ | 51 | 91 | $3,7,13,17$ |
| 64 | $(4,16)$ | 69 | 133 | $3,7,19,23$ |

All products and both arithmetic-function jumps in this table
were checked directly with integer trial division and divisor sums.

## 4. Counting the complete semiprime sector

Let $N_h(X)$ count the solutions of (1) with a semiprime endpoint
and $n\le X$. The theorem gives a finite disjoint decomposition
over even factor pairs $d<b$, $db=h$, with

$$p\le U_{d+b}(X)
:=\frac{\sqrt{(d+b)^2+4X}-(d+b)}2\sim\sqrt X. \tag{6}$$

**Unconditional upper bound.** For every fixed $h\ge1$,

$$N_h(X)\ll_h\frac{\sqrt X}{(\log X)^4}
\qquad(X\longrightarrow\infty). \tag{7}$$

When $12\nmid h$, the stronger empty-or-finite classification
above applies. When $12\mid h$, apply the standard Selberg
upper bound to each admissible four-tuple. A primary exposition is
Tao's [Notes 4, Theorem 32 and Exercise 34](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/).
Its hypotheses hold: the local forbidden-root count
$\nu_\ell=\#(\mathcal H_{d,b}\bmod\ell)$ is less than $\ell$,
and equals $4$ outside the finite prime support of

$$d^2b^2(d+b)(b-d).$$

For squarefree moduli the exact root count is the product of
these counts by CRT. The resulting prime-tuple upper bound is
$O_{d,b}(U/(\log U)^4)$. Insert (6) and sum over the finitely
many factor pairs. This invokes only an upper-bound sieve, and
gives no positive lower bound or infinitude.

**Conditional asymptotic.** Assume the Hardy--Littlewood
prime-tuple conjecture for these finitely many fixed tuples.
For $12\mid h$, let

$$\mathfrak S(d,b)=\prod_\ell
\frac{1-\nu_\ell/\ell}{(1-1/\ell)^4}>0.$$

The product converges absolutely because $\nu_\ell=4$ away
from the finite exceptional prime support just displayed. Then

$$N_h(X)\sim
16\left(\sum_{\substack{db=h\\0<d<b\\d,b\text{ even}}}
\mathfrak S(d,b)\right)\frac{\sqrt X}{(\log X)^4}. \tag{8}$$

The factor $16$ comes from
$(\log\sqrt X)^{-4}=16(\log X)^{-4}$.
There is no overlap factor to insert, by the uniqueness in §2.
At least one tuple is admissible when $12\mid h$: take
$(d,b)=(2,h/2)$. Thus this same conjecture predicts infinitely
many semiprime-sector solutions exactly for shifts divisible by
twelve. The conditional formula is not an unconditional conclusion.

As an explicit comparison, $h=24$ has the two families
$(d,b)=(2,12),(4,6)$. Relative to the usual $h=12$ tuple,
their singular series are respectively $8/3$ and $2$ times
$\mathfrak S(2,6)$. Only the local factors at $5,7$ change:
both tuples have three rather than four offsets at $5$, and the
first also has three rather than four at $7$.
Consequently (8) predicts

$$\frac{N_{24}(X)}{N_{12}(X)}\longrightarrow\frac{14}{3}.$$

This ratio statement assumes the indicated prime-tuple asymptotics.

## 5. Formal scope and reproduction

[JumpSemiprimeShifts.lean](JumpSemiprimeShifts.lean) imports only
Mathlib. It proves the exact arbitrary-$h$ classification from
ordered distinct-prime endpoint factorizations, its converse with
both actual arithmetic-function jumps, and the shift restriction
$4\mid h$ and $(p=3\text{ or }12\mid h)$.
The one-endpoint passage via (3),(4), the complete admissibility
criterion and the analytic counts are classical proofs in this
manuscript. We do not represent them as new Lean theorems.

The pinned environment is Lean 4.33.1 with Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. From that checkout:

```sh
lake env lean -DwarningAsError=true /absolute/path/JumpSemiprimeShifts.lean
```

Strict source compilation and a separate exact-source-copy audit both
finished with exit code $0$. The audit repeated the full equivalence
signature, checked the actual $h=16$ jumps at $39,55$, and printed
the axioms of all five public theorems. They use only `propext`,
`Classical.choice`, `Quot.sound` (the modulo-three lemma uses only
`propext`, `Quot.sound`), with no `sorryAx` or native-evaluation
axiom.

A finite exact sieve comparison for every $1\le h\le120$ and
$4\le n\le50000$ found 123 solutions in the one-semiprime sector.
Enumerating the prime quartets in (2) gave exactly the same set
in the reverse direction, and all parity and exceptional-sector
bounds passed. This finite check is corroboration; the unrestricted
classification follows from the proof, with the factorized-endpoint
equivalence additionally checked in Lean.

This solves the stated semiprime-endpoint subproblem for all shifts.
It does not settle the original $h=12$ root or its remaining
nonsemiprime endpoints, and it makes no novelty claim for the
previously published $h=12$ theorem.
