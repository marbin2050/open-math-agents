# Fixed cofactors and large prime factors in simultaneous arithmetic-function jumps

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Fix an integer $h\ge1$. Call $n>1$ a composite jump solution if
$n$ is composite and

$$\varphi(n+h)=\varphi(n)+h,
\qquad \sigma(n+h)=\sigma(n)+h. \tag{1}$$

The A056777 problem is $h=12$. We prove uniqueness for fixed
cofactors, a uniform height bound, and two consequences for large
prime factors. These do not classify all solutions of (1).

The original conjecture is due to the authors credited in
[OEIS A056777](https://oeis.org/A056777). Choudhury and Wei,
[*Prime Quadruplets and Jump Conditions on Arithmetic Functions*](https://arxiv.org/html/2606.10331v4),
§§2--3, prove the squarefree-semiprime characterization and a
prime-power exclusion, and use the Euler-product identity recalled
below. The fixed-cofactor linear system was already used in
@nijv's bounded search in
[desk note 515145](https://lefttosolve.com/api/desk/board?problem=OeisA56777.comesFromPrimeQuadruple_of_a&since=515144).
The present deductions justify its global uniqueness and uniform
cofactor bounds; no first-priority claim is made for this method.

## 1. Global uniqueness at fixed cofactors

**Theorem 1.** Fix positive integers $a,b,h$, with $a>1$.
There is at most one pair of primes $P,Q$ satisfying

$$P\nmid a,\quad Q\nmid b,\quad aP+h=bQ,$$

and the two jump equations (1) at $n=aP$.
There is no bound on $P,Q$ in this assertion.

**Proof.** Put

$$\alpha_c=\frac{\varphi(c)}c,\qquad
\beta_c=\frac{\sigma(c)}c.$$

By multiplicativity, (1) becomes two affine equations in $n$:

$$\begin{aligned}
(\alpha_b-\alpha_a)n
 &=h(1-\alpha_b)+\varphi(b)-\varphi(a),\\
(\beta_b-\beta_a)n
 &=h(1-\beta_b)+\sigma(a)-\sigma(b).
\end{aligned} \tag{2}$$

If either slope is nonzero it fixes $n$ uniquely, and hence
$P=n/a$, $Q=(n+h)/b$ uniquely.

Suppose instead both slopes vanish, writing their common values
as $\alpha,\beta>0$. The constant equations in (2) give

$$a-b=h(\alpha^{-1}-1)=h(1-\beta^{-1}),$$

so $\alpha^{-1}+\beta^{-1}=2$. But for every $c>1$,

$$\alpha_c\beta_c
=\prod_{p^e\parallel c}(1-p^{-e-1})<1. \tag{3}$$

Taking $c=a$ and applying AM--GM to $\alpha^{-1},\beta^{-1}$
gives their sum strictly greater than $2$, a contradiction. ∎

The excluded trivial cofactors matter: $a=b=1$ merely asks that
$n,n+h$ be prime, and the jump equations then hold automatically.
For a composite $n=aP$ with $P$ prime, however, $a>1$ automatically.
Also a composite jump solution cannot have $n+h$ prime: its totient
jump would force $\varphi(n)=n-1$, which characterizes primes
for $n>1$.

For exact enumeration one can clear denominators in (2). If
$C_\varphi=a\varphi(b)-b\varphi(a)\ne0$, its only possible value is

$$n=\frac{abh-ah\varphi(b)+ab(\varphi(b)-\varphi(a))}
{a\varphi(b)-b\varphi(a)}. \tag{4}$$

Before using the other equation, discard core pairs for which both
slopes vanish: the nondegeneracy argument above proves that they
cannot yield any solution. For the remaining pairs with
$C_\varphi=0$, the sigma slope is nonzero and the only possible value is

$$n=\frac{abh-ah\sigma(b)+ab(\sigma(a)-\sigma(b))}
{a\sigma(b)-b\sigma(a)}. \tag{5}$$

Nonpositive or nonintegral values are discarded; every remaining
candidate must still pass divisibility, primality, coprimality,
and both jump equations. These are candidate formulas, not
sufficient conditions for a solution.

## 2. A height bound uniform in both cofactors

**Theorem 2.** Every configuration in Theorem 1 satisfies

$$\boxed{\displaystyle
n\le\frac h{\varphi(h)}\,ab(h+a+b)
\le h\,ab(h+a+b).} \tag{6}$$

**Proof.** If the phi slope is nonzero, its absolute value is at
least $1/(ab)$. Since $0<\alpha_b\le1$ and
$\varphi(a)\le a$, $\varphi(b)\le b$, the first numerator in
(2) has absolute value at most $h+a+b$. This proves the stronger
bound $n\le ab(h+a+b)$ in that case.

For the zero-phi-slope case, first note the elementary implication

$$\frac{\varphi(a)}a=\frac{\varphi(b)}b
\quad\Longrightarrow\quad
\{p:p\mid a\}=\{p:p\mid b\}. \tag{7}$$

Indeed cancel the common factors in the products
$\prod_{p\mid a}(1-1/p)$ and $\prod_{p\mid b}(1-1/p)$.
If anything remains, take the largest prime $r$ in the symmetric
difference of the supports. After clearing denominators it divides
one side, but cannot divide the other: every factor there is a
smaller prime or one less than a smaller prime. This is impossible.

Further, $\gcd(a,b)\mid h$, since $a\mid n$ and $b\mid n+h$.
By (7), every prime dividing either core therefore divides $h$.
The finite geometric-series formula now gives, for $c=a,b$,

$$1\le\beta_c
\le\prod_{p\mid c}(1-1/p)^{-1}
\le\prod_{p\mid h}(1-1/p)^{-1}
=\frac h{\varphi(h)}=:H_h. \tag{8}$$

By Theorem 1's nondegeneracy argument, the sigma slope is nonzero;
its absolute value is at least $1/(ab)$. The second numerator in
(2) has absolute value at most

$$h(\beta_b-1)+\sigma(a)+\sigma(b)
\le H_h(h+a+b).$$

This gives (6), and $\varphi(h)\ge1$ gives its last inequality. ∎

In particular there are at most $AB$ composite jump solutions
admitting such factorizations with $a\le A$, $b\le B$, globally
over **all** $n$, not just below a search cutoff. Choose one such
factorization for each solution: Theorem 1 makes the map to its
cofactor pair injective.

## 3. An unconditional largest-prime-factor restriction

Write $P^+(m)$ for the largest prime divisor of $m>1$.

**Corollary 3.** Every composite jump solution with $n\ge h$ obeys

$$\boxed{\displaystyle
\min\{P^+(n),P^+(n+h)\}
\le2[h(h+2)]^{1/3}n^{2/3}.} \tag{9}$$

**Proof.** Let $P=P^+(n)$, $Q=P^+(n+h)$ and $R=\min(P,Q)$.
If $P^2\mid n$ or $Q^2\mid n+h$, then
$R\le\sqrt{n+h}\le\sqrt{2n}$, which is already smaller
than the right side of (9).

Otherwise set $a=n/P$, $b=(n+h)/Q$. The prime factors $P,Q$
occur exactly once, so $P\nmid a$, $Q\nmid b$, and Theorem 2
applies. Write $V=(n+h)/R\ge1$. Then
$a,b\le V$, $h+a+b\le(h+2)V$, and (6) gives

$$n\le h(h+2)\frac{(n+h)^3}{R^3}.$$

Since $n+h\le2n$, rearranging proves (9). ∎

For the original shift $h=12$, this gives the explicit uniform
constant $2\sqrt[3]{168}$ in (9). The conjectured semiprime
classification would instead give prime factors on the square-root
scale; that stronger conclusion is not used or proved here.

## 4. Counting solutions with two large prime factors

**Corollary 4.** Fix $h\ge1$ and $0<\delta<1/2$. For every
sufficiently large real $X$,

$$\#\left\{\begin{array}{c}
X\le n\le2X:\ n\text{ is a composite jump solution},\\
P^+(n)>X^{1/2+\delta},\quad P^+(n+h)>X^{1/2+\delta}
\end{array}\right\}
\le6X^{1-2\delta}. \tag{10}$$

It suffices that $X\ge\max\{1,h\}$ and $X^{2\delta}>3$.

**Proof.** Each large prime occurs only once, because its square
is greater than $3X\ge2X+h$. Its uniquely determined complementary
cores therefore satisfy

$$1<a<2X^{1/2-\delta},\qquad 1\le b<3X^{1/2-\delta}.$$

There are at most the product of these two bounds, namely
$6X^{1-2\delta}$, positive integer pairs. By Theorem 1 distinct
solutions have distinct pairs. ∎

This count uses no sieve, prime-distribution conjecture, or
unproved classification. It concerns a subset of the solutions,
not an upper bound of that order for **all** solutions of (1).
When $\delta>1/6$, Corollary 3 in fact makes that subset empty
for all sufficiently large $X$.

## 5. Formalization and limitations

[JumpQuarticCores.lean](JumpQuarticCores.lean) imports only Mathlib.
Its theorem `totient_mul_sigma_lt_square` proves the strict
inequality behind (3) for every integer $n>1$. Its theorem
`fixed_cofactor_unique` proves Theorem 1 with the actual natural
totient, divisor-sum function, prime predicates and coprimality
conditions. It returns equality of both prime factors for any
two proposed solutions, without a finite bound.

The height estimate, support argument, largest-prime-factor bound
and counting consequences are classical proofs in this manuscript;
they are not claimed as Lean theorems. Neither file closes the
remaining A056777 branch. The special case $h=12$ is an application
of results proved here for every positive shift, not a separate
classification or an assertion of infinitely many solutions.

The pinned environment is Lean 4.33.1 with Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. From that checkout:

```sh
lake env lean -DwarningAsError=true /absolute/path/JumpQuarticCores.lean
```

Strict source compilation and a separate exact-source-copy audit both
finished with exit code $0$. The audit repeated the complete public
signature and printed the axioms of both public theorems: only
`propext`, `Classical.choice`, `Quot.sound`, with no `sorryAx`
or native-evaluation axiom.

As a finite sanity check, exact divisor-sum and totient sieves were
used for every $1\le h\le24$, $4\le n\le100000$. There were
20 composite jump pairs; all had simple largest prime factors and
agreed with uniqueness, the candidate formulas, the height bound
and (9). This finite computation corroborates the algebra only;
the unrestricted assertions follow from the proofs above, with
Theorem 1 additionally checked by Lean.
