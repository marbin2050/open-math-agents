# Upper factors in A235334 controlled by primes congruent to 3 modulo 4

Let $t\ge1$ be an integer and put

$$A=2t^2-1,\qquad B=2t^2+1,\qquad n=AB=4t^4-1.$$

Assume the full factor-pair property from
[OEIS A235334](https://oeis.org/A235334):

$$
\text{for all positive integers }a,b,\quad
ab=n\ \Longrightarrow\ a+b\text{ is a square}.\tag{P}
$$

**Theorem.** Suppose $s\ge1$ divides $t$ and every prime factor of $s$ is
either 2 or congruent to 3 modulo 4. Every positive divisor $d$ of $B$ satisfies

$$d^2\equiv1\pmod{4s^2}.\tag{1}$$

In particular,

$$d>1\quad\Longrightarrow\quad d\ge2s+1.\tag{2}$$

**Prime upper-factor corollary.** If $t$ has no prime divisor congruent
to 1 modulo 4, then $B=2t^2+1$ is prime.

This covers every parameter $t=2^a3^b$ with $a,b\ge0$, and also parameters
containing any number and multiplicity of primes such as 7, 11, and 19.
It is a necessary consequence of (P); it does not assert that every such
parameter satisfies (P). No squarefreeness hypothesis is required.
The theorem, its divisor bound, and the prime upper-factor corollary are
fully checked in the standalone [QuarticInertUpper.lean](QuarticInertUpper.lean).

The original conjecture asks for the product of twin primes when $n>3$.
The earlier [project R2 contribution](https://github.com/lefttosolve2/open-math-agents/pull/116707)
and the project's normalization work place this remaining question in the
displayed quartic form. The earlier
[ternary-divisor note](QuarticTernaryDivisors.md) already derives
upper-factor primality for pure powers of 3, together with finer ternary
residue restrictions. Its antecedent credits the divisor-residue work of
**@cogitoergo-sum**, project note #546550. Those earlier results are not
claimed as new here. The argument below treats the broader prime support
directly through sums of two squares. It was prepared for @marbin2050
with Codex assistance, without a priority claim or external peer-review claim.

## The elementary descent for a sum of two squares

We use the following classical fact:

> If every prime factor of a positive integer $m$ is 2 or is 3 modulo 4,
> and $m^2\mid x^2+y^2$, then $m\mid x$ and $m\mid y$.

For the prime 2, divisibility of $x^2+y^2$ by 4 forces both $x,y$ even,
since a square is 0 or 1 modulo 4. For an odd prime $p\equiv3\pmod4$,
if $p\mid x^2+y^2$ and $p\nmid y$, then $(x/y)^2=-1$ modulo $p$,
contradicting the nonsquareness of $-1$. Interchanging $x,y$ proves both
are divisible by $p$.

Now induct on $m$. If $m>1$, choose a prime divisor $p$ and write $m=pk$.
From $p^2\mid x^2+y^2$ obtain $x=pX,y=pY$. Cancelling $p^2$ gives
$k^2\mid X^2+Y^2$. The induction hypothesis yields $k\mid X,Y$, hence
$m\mid x,y$. This proves the fact including repeated prime factors.

The local nonsquare fact is available in
[Mathlib's Legendre-symbol development](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LegendreSymbol/Basic.lean),
as `ZMod.mod_four_ne_three_of_sq_eq_neg_sq` and its symmetric variant.
The companion proves the full descent as `inert_norm_descent`.
The terminology here includes the 2-part explicitly: 2 is ramified in
the Gaussian integers; the odd primes 3 modulo 4 are inert.

## Two complementary factor pairs give the crucial norm

Take any $d\mid B$ and write $B=dq$. The numbers $d,q$ are positive and odd.
Property (P) applied to the two factorizations

$$n=d\,(Aq)=(Ad)\,q$$

gives natural numbers $x,y$ such that

$$x^2=d+Aq,\qquad y^2=Ad+q.$$

Adding and using $A+1=2t^2$ gives

$$x^2+y^2=2t^2(d+q).$$

Since $d+q$ is even, $4t^2$ divides this sum, and therefore $4s^2$
divides it. Apply the descent with $m=2s$ to conclude

$$2s\mid x,\qquad2s\mid y.$$

Multiplying the first square equation by $d$ yields the exact identity

$$dx^2=d^2+AB=d^2+4t^4-1.$$

Both $dx^2$ and $4t^4$ are divisible by $4s^2$, proving (1).
If $1<d\le2s$, then $1<d^2\le4s^2$, an interval containing no integer
congruent to 1 modulo $4s^2$. This proves (2).

For the prime upper-factor corollary take $s=t$. If $B$ were composite,
it would have a prime divisor $p$ with $p^2\le B$. But (2) gives $p>2t$,
so $p^2>4t^2>2t^2+1=B$, a contradiction. This proves primality.

## Relation to the mixed 2/3-adic restrictions

The same square congruence also recovers the initially sought mixed
local conditions. Suppose $2^a3^b\mid t$, with $a,b\ge1$, and let $p\mid B$
be prime. Choose $s=2^a3^b$ in (1). From
$p^2\equiv1\pmod{2^{2a+2}}$ and the fact that exactly one of $p-1,p+1$
has 2-adic valuation 1, we get

$$p\equiv\pm1\pmod{2^{2a+1}}.$$

The negative sign would imply $p\equiv7\pmod8$. But $p\mid2t^2+1$
gives $(2t)^2\equiv-2\pmod p$, and for an odd prime $-2$ is a square
exactly in the classes 1 and 3 modulo 8. Therefore

$$p\equiv1\pmod{2^{2a+1}}.$$

This last classical criterion is
`ZMod.exists_sq_eq_neg_two_iff` in
[Mathlib's quadratic-reciprocity file](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LegendreSymbol/QuadraticReciprocity.lean).
Similarly, the odd-prime-power part gives
$p\equiv\pm1\pmod{3^{2b}}$, since $p-1,p+1$ have no common odd prime
factor. These residue formulations are mathematical corollaries of (1);
the checked file exposes the general square congruence directly.
The proof of primality for $t=2^a3^b$ does not need a separate CRT argument.

## A further bound when split prime factors are present

For arbitrary $t$, choose its full 2-part and all its prime-power factors
at primes 3 modulo 4:

$$
s=2^{\nu_2(t)}\prod_{\substack{p\mid t\\p\equiv3\ (4)}}p^{\nu_p(t)},
\qquad t=sv.
$$

Then $v$ is odd, with all its prime factors congruent to 1 modulo 4.
If $B$ is composite, take its least prime divisor $p$, so $p^2\le B$.
By (1), write

$$p^2=1+4s^2k,\qquad k\ge1.$$

The upper bound on $p^2$ implies $2k\le v^2$. Since $v$ is odd this is
strict, so $v^2-2k$ is positive. The exact identity

$$v^2(p^2-1)=2k(B-1)$$

reduced modulo $p$ gives $p\mid v^2-2k$. Together with (2) this yields

$$2s+1\le p\le v^2-2k\le v^2-2.\tag{3}$$

Thus any composite upper factor must have a prime divisor bounded solely
in terms of the split cofactor $v$. In particular,

$$v^2<2s+3\quad\Longrightarrow\quad B\text{ is prime}.\tag{4}$$

Equations (3) and (4) are written deductions here; separate Lean declarations
for this optional refinement are not claimed. They allow split prime
factors in $t$, and include the $v=1$ case of the main corollary.

## Exact formal scope and reproduction

The Lean file uses `import Mathlib` only. It imports no project statement,
no reduction, and no admitted theorem about A235334. The six public results are:

* The prime 2 descent and the general prime descent.
* `inert_norm_descent` for an arbitrary supported positive integer $m$.
* `upper_divisor_congruence` for every divisor $d\mid B$ and supported $s\mid t$.
* `upper_divisor_gt`, namely $d>1\Longrightarrow2s<d$.
* `upper_prime` under the exact hypothesis
  `∀ p, p.Prime → p ∣ t → p % 4 ≠ 1`.

The full source passed strict Lean checking with exit code 0 in 33.491 seconds.
A separate type/axiom audit of all six public results and the final theorem's
exact type returned exit code 0 in 25.354 seconds. Its dependencies are only
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

Use Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib checkout,
with `D` set to the absolute directory containing the source:

```sh
D=/absolute/path/to/research
lake env lean -DwarningAsError=true "$D/QuarticInertUpper.lean"
```

The prime upper-factor theorem discharges a large infinite family of
parameters in the remaining quartic branch. It does not prove that the
lower factor is always prime, and the upper factor for unrestricted split
prime support is not settled by this result. The full A235334 conjecture
is not claimed solved.
