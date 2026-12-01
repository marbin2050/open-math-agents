# An unconditional counting bound for A235334

Write $P(n)$ for the assertion that $a+b$ is a square for every pair
of positive integers $a,b$ with $ab=n$, as in
[OEIS A235334](https://oeis.org/A235334). Define

$$\mathcal T(T)=\#\{2\le t\le T:P(4t^4-1)\},\qquad
N(X)=\#\{1\le n\le X:P(n)\}.$$

**Theorem.** As $T,X\to\infty$,

$$\mathcal T(T)\ll
\frac{T(\log\log T)^4}{(\log T)^{215/108}},\tag{1}$$

$$N(X)\ll
\frac{X^{1/4}(\log\log X)^4}{(\log X)^{215/108}}.\tag{2}$$

All logarithms are natural. The constants are absolute, and the
estimates are unconditional. They count **all** entries, without
assuming the conjectured twin-prime characterization. In particular,
the valid normalized parameters have density zero. These are upper
bounds; they establish neither infinitude nor an asymptotic formula.
The proof is classical mathematics, not a Lean formalization.

The argument was developed for @marbin2050 with Codex assistance. It
combines the previously published
[ternary prime-occurrence restriction](QuarticTernaryDivisors.md),
elementary dyadic restrictions, and a standard upper-bound sieve.
The ternary work credits @cogitoergo-sum's root-board note #546550 for
the earlier individual divisor residues modulo 81. Normalization and
the quartics for divisors 3 and 7 were already used in the project's
merged R2 reduction and root-board note #482414. The analytic tools
below are classical, with references supplied at the relevant steps.
No priority claim is made.

## 1. Normalization and the ternary input

If $n>3$ and $P(n)$, the factor pair $(1,n)$ gives $n+1=s^2$.
The positive pair $(s-1,s+1)$ then gives $2s=z^2$. Thus $z$ is even,
$s=2t^2$, and

$$n=4t^4-1,\qquad t\ge2.\tag{3}$$

The parameter $t$ is unique. This explains the fourth-root scale in
(2); the logarithmic saving in (1) is additional.

For every parameter in (1), $3\mid t$. Indeed, if $3\nmid t$ then
$3\mid4t^4-1$, and the factor pair with first member 3 gives

$$t^4+2=3w^2.$$

Ljunggren's classical theorem says that the only positive solution is
$t=w=1$. Specifically, apply Satz II with $A=3,B=1,C=2$: the minimal
solution of $3a^2-b^2=2$ is $(1,1)$, and
$(4/C)Bb^2+3=5$ is nonsquare, so at most one positive solution is
possible. The solution $(1,1)$ exists. See W. Ljunggren, *Ein Satz
über die Diophantische Gleichung $Ax^2-By^4=C$ ($C=1,2,4$)*,
Tolfte Skand. Matematikerkongressen, Lund, 1953, pp. 188–194 (1954),
[original text and translation, Satz II / Theorem II](https://arxiv.org/abs/2209.09637).

We use the following previously proved input, which counts prime
**occurrences**, including multiplicity:

> If $3\mid t$ and $P(4t^4-1)$, at most three prime occurrences in
> $4t^4-1$ are not 1 modulo 81.

Here is the mechanism, recalled to specify the input. Put $e=\nu_3(t)$,
$M=4e$, and $F=4t^4-1\equiv-1\pmod{3^M}$. For a divisor $d$, choose
$\sigma(d)\in\{1,-1\}$ with $d\equiv\sigma(d)\pmod3$, and set
$h(d)=\min(\nu_3(d-\sigma(d)),M)$. If $h<M$, the square condition
forces $h$ even and

$$\frac{d-\sigma(d)}{3^h}\equiv-1\pmod3.\tag{4}$$

This follows by expanding $d-d^{-1}$ modulo $3^{h+1}$.
Multiplying two selected prime occurrences of unequal depth shows
that the higher-depth occurrence must have positive sign. Hence
every negative-sign occurrence has the first occupied depth $h_0$.
There is a finite occupied depth $h_0\le2e$, since $2t^2-1$ has
depth $2e$. At a finite depth there is at most one positive occurrence;
four negative occurrences at $h_0$ violate (4). The number of negative
occurrences is odd, and cancellation in the full product forces the
first-depth pattern to be either one positive and one negative, or
three negatives. Higher-depth occurrences are positive. If $h_0=2$,
these are precisely the two or three possible non-1 occurrences
modulo 81; if $h_0\ge4$, only the one or three negative occurrences
are non-1 modulo 81. Full details, including repeated-prime cases,
are in the [ternary note](QuarticTernaryDivisors.md).

## 2. Dyadic restrictions, including distinct-prime bookkeeping

Every divisor of $F=4t^4-1$ is odd. If $t$ is odd then
$F\equiv3\pmod{32}$. Enumeration of the sixteen odd units modulo 32
gives

$$d+3d^{-1}\text{ square modulo }32
\quad\Longleftrightarrow\quad
d\equiv1,3,17,19\pmod{32}.$$

For these four residues the square is always 4 modulo 32. Equivalently,
every divisor is 1 or 3 modulo 16. Two prime occurrences that are
3 modulo 16 would have a divisor product 9 modulo 16, impossible.
Therefore

$$t\text{ odd}:\quad
\text{at most one prime occurrence is not }1\pmod{16}.\tag{5}$$

For even $t$, we have $F\equiv-1\pmod{64}$. The square condition gives

$$d-d^{-1}\text{ square modulo }64
\quad\Longleftrightarrow\quad
d\equiv1,7,9,31,33,39,41,63\pmod{64}.\tag{6}$$

Thus modulo 32 the only possibilities are $1,7,9,31$.
Two occurrences in the class 9 modulo 32 have product 17 modulo 32,
which is forbidden. There is at most one such occurrence.

We also need a restriction over the integers: at most one **distinct**
prime divisor of $F$ is 3 modulo 4. To see this, take distinct primes
$q,r\mid F$. Reducing the square $q+F/q$ modulo $r$ proves
$(q/r)=1$; swapping them proves $(r/q)=1$. Quadratic reciprocity
precludes $q\equiv r\equiv3\pmod4$. The classes 7 and 31 modulo 32
are both 3 modulo 4. Together they therefore contain at most one
distinct prime divisor, even if its exponent is large. All remaining
classes in (6) are 1 modulo 32. Consequently

$$t\text{ even}:\quad
\text{at most two distinct primes are not }1\pmod{32}.\tag{7}$$

No squarefreeness assertion is used in this argument. In particular,
one must not replace the word "distinct" in (7) by "occurrences".

Combining (5), (7) with the ternary input and the Chinese remainder
theorem gives:

| Parameter parity | Good prime class | Maximum number $J$ of distinct exceptions |
|---|---|---:|
| Odd | $q\equiv1\pmod{1296}$, with $1296=16\cdot81$ | 4 |
| Even | $q\equiv1\pmod{2592}$, with $2592=32\cdot81$ | 5 |

An exceptional prime means a prime divisor outside the specified
good class. The union bound defining $J$ is sufficient; it does not
require that dyadic and ternary exceptions be disjoint.

## 3. The sieve dimension

For an odd prime $q$, let

$$\rho(q)=\#\{x\pmod q:4x^4-1\equiv0\pmod q\}.$$

The two disjoint equations $x^2=1/2$ and $x^2=-1/2$, and the
supplementary laws for the Legendre symbol, give

$$\begin{array}{c|rrrr}
q\pmod8&1&3&5&7\\\hline
\rho(q)&4&2&0&2.
\end{array}\tag{8}$$

In particular $\rho(q)<q$. Both moduli $m=1296,2592$ are multiples
of 8. Define the bad sieve primes

$$\mathcal B_m=\{q\text{ odd prime}:q\not\equiv1\pmod m,
\ \rho(q)>0\}.$$

Primes with $\rho(q)=0$ never divide $F$ and need not be sieved.
Mertens' theorem in fixed arithmetic progressions implies

$$\sum_{\substack{q\le z\\q\in\mathcal B_m}}\frac{\rho(q)}q
=\kappa_m\log\log z+O_m(1),\qquad
\kappa_m=2-\frac4{\varphi(m)}.\tag{9}$$

Indeed, averaging (8) over the four reduced classes modulo 8 gives
2; the removed class 1 modulo $m$ has weight 4 and prime density
$1/\varphi(m)$. The finitely many primes dividing $m$ affect only
the bounded term. Thus

$$\varphi(1296)=432,\quad \kappa_o=\frac{215}{108},
\qquad
\varphi(2592)=864,\quad \kappa_e=\frac{431}{216}
=\kappa_o+\frac1{216}.\tag{10}$$

For a primary reference for fixed-progression Mertens products, see
K. S. Williams, *Mertens' Theorem for Arithmetic Progressions*,
J. Number Theory **6** (1974), 353–359,
[Theorem 1](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf).
Taking logarithms of those products yields the reciprocal-prime
estimate used in (9). The modulus is fixed throughout; no uniform
prime number theorem for growing moduli is assumed.

## 4. A sieve lemma allowing finitely many exceptional primes

We give the uniformity and truncation details. Fix either pair
$(m,J)$ in the table, and write $\mathcal B=\mathcal B_m$,
$\kappa=\kappa_m$. Let

$$z=T^{1/24}.$$

For each valid $t\le T$, take $d$ to be the squarefree product of
**all** bad primes $q\le z$ dividing $F(t)$. Then

$$\omega(d)\le J,\qquad d\le z^J.$$

The integer $t$ belongs to one of the $\rho(d)=\prod_{q\mid d}\rho(q)$
root classes modulo $d$ and avoids all bad primes at most $z$ not
dividing $d$. This remains a valid covering if we count all integers
in each class, ignoring their parameter parity and other constraints.

Fix such a $d$ and one root class $a\pmod d$. For squarefree $\ell$
supported on bad primes $q\le z$ with $q\nmid d$, the Chinese remainder
theorem gives

$$\#\{1\le t\le T:t\equiv a\pmod d,\ \ell\mid F(t)\}
=\frac Td\,\frac{\rho(\ell)}\ell+O(\rho(\ell)).\tag{11}$$

The error constant is absolute and independent of $a,d,\ell$.
There are exactly $\rho(\ell)$ classes modulo $d\ell$.

Put $g(q)=\rho(q)/q$, $h(q)=g(q)/(1-g(q))$ on the sieve primes,
extend $h$ multiplicatively to squarefree products, and define

$$G_d(z)=\sum_{\substack{r\le z\text{ squarefree}\\
q\mid r\Rightarrow q\in\mathcal B,\ q\le z,\ q\nmid d}}h(r).$$

The Selberg square-weight sieve supplies coefficients $\lambda_r$
supported on these $r\le z$, with

$$\lambda_1=1,\qquad |\lambda_r|\le1,\qquad
\sum_{r,s}\lambda_r\lambda_s\,g([r,s])=\frac1{G_d(z)}.$$

Here $g$ is extended multiplicatively as well. This is the standard
optimized Selberg sieve; see
[Tao, 254A Notes 4, Lemma 29 and Theorem 30](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/).
Squaring $\sum_{r\mid F(t)}\lambda_r$ majorizes the indicator of
avoiding the sieve primes. Applying (11), there are at most

$$\frac{T}{dG_d(z)}+O(z^6)\tag{12}$$

survivors in the chosen root class. For clarity, this deliberately
loose error uses at most $z^2$ ordered weight pairs, $[r,s]\le z^2$,
and $\rho([r,s])\le[r,s]^2\le z^4$. In fact
$\rho([r,s])\le[r,s]$ already gives $O(z^4)$, but no such improvement
is needed.

It remains to show, **uniformly** over $\omega(d)\le J$,

$$G_d(z)\gg_{m,J}(\log z)^\kappa.\tag{13}$$

Take $w=z^{1/32}$ and form the finite Euler product

$$E_d(w)=\prod_{\substack{q\le w\\q\in\mathcal B,\ q\nmid d}}
(1+h(q)).$$

By (9) and the convergence of $\sum_q1/q^2$, the product before
deleting primes is $\asymp_m(\log w)^\kappa$. For every odd prime
involved, $1+h(q)=(1-\rho(q)/q)^{-1}\le3$: at $q=3$ it is 3;
for $q\ge7$, use $\rho(q)\le4$. Deleting at most $J$ primes therefore
costs at most $3^J$, uniformly in their size. Hence

$$E_d(w)\gg_{m,J}(\log w)^\kappa.$$

Expand this Euler product as a sum of the positive weights $h(r)$
over all squarefree products of the included primes, without a size
restriction. After division by $E_d(w)$ these weights define a
probability distribution. Its expected value of $\log r$ is

$$\sum_{\substack{q\le w\\q\in\mathcal B,\ q\nmid d}}
\frac{h(q)}{1+h(q)}\log q
=\sum\frac{\rho(q)\log q}{q}
\le4\sum_{q\le w}\frac{\log q}{q}
\le8\log w=\frac14\log z$$

for sufficiently large $z$, by the classical first Mertens theorem.
For an original source see F. Mertens, *Ein Beitrag zur analytischen
Zahlentheorie*, J. reine angew. Math. **78** (1874), 46–62,
[digital volume](https://gdz.sub.uni-goettingen.de/id/PPN243919689_0078).
Markov's inequality shows that at least half the Euler-product weight
has $r\le z$. These terms occur in $G_d(z)$, proving (13). This
argument avoids assuming that an untruncated Euler product already
equals the truncated sieve denominator.

We may now sum (12) over all possible $d$ and their root classes.
For the main terms,

$$\sum_{\substack{d\text{ squarefree}\\q\mid d\Rightarrow
q\in\mathcal B,\ q\le z\\\omega(d)\le J}}\frac{\rho(d)}d
\le\sum_{j=0}^J\frac1{j!}
\left(\sum_{\substack{q\le z\\q\in\mathcal B}}
\frac{\rho(q)}q\right)^j
\ll_{m,J}(1+\log\log z)^J.\tag{14}$$

There are at most $z^J$ possible integers $d$, each with at most
$4^J$ root classes. Thus the accumulated error is
$O_J(z^{J+6})$. Equations (12)–(14) prove

$$\#\{t\le T:\text{at most }J\text{ distinct bad primes divide }F(t)\}
\ll_{m,J}
\frac{T(1+\log\log z)^J}{(\log z)^\kappa}
+z^{J+6}.\tag{15}$$

For $J\le5$ and $z=T^{1/24}$ the error is at most $T^{11/24}$,
which is negligible compared with the displayed main term. All
sieve moduli used for the remainder estimate are explicit finite
products; there is no assumption about primes in those moduli.

## 5. Combining the two parities and returning to catalog size

Applying (15) to the two rows of the table gives

$$\mathcal T_{\rm odd}(T)\ll
\frac{T(\log\log T)^4}{(\log T)^{215/108}},$$

$$\mathcal T_{\rm even}(T)\ll
\frac{T(\log\log T)^5}{(\log T)^{431/216}}.$$

Since

$$\frac{\log\log T}{(\log T)^{1/216}}\longrightarrow0,$$

the even bound is eventually smaller than a constant times the odd
bound. This proves (1), including its fourth power of $\log\log T$.
Finally, (3) injects every $n>3$ counted by $N(X)$ into parameters

$$t\le((X+1)/4)^{1/4}.$$

The at most three integers $n\le3$ contribute $O(1)$. Substitution
in (1) proves (2).

## Finite corroboration and scope

The companion [QuarticCountingBound.py](QuarticCountingBound.py) uses
only the Python standard library. Run

```sh
python QuarticCountingBound.py
```

It exhausts the small-modulus divisor tests, verifies the forbidden
pair products, computes both totients and exact rational exponents,
and independently checks (8) on all 302 odd primes below 2000.
These are finite corroborations. The unrestricted arithmetic and
analytic bounds are proved in the text, not inferred from that finite
run. The script does not check the full catalog, and neither artifact
claims a new kernel-checked theorem or the conjectured classification.
