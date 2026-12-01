# Quantitative bounds for matching prefixes of powers of two and five

Let $a(n)$ be [OEIS A088995](https://oeis.org/A088995): the least positive
integer $k$ for which $2^k$ and $5^k$ each have at least $n$ decimal digits
and their first $n$ digits agree. The offset is $n=1$, and the first terms
are $5,98,1068,1068$. The conjecture is

$$
\log\bigl(a(n)/10^n\bigr)=O(\log\log n).
$$

The following are weaker, unconditional consequences of classical
Diophantine approximation:

1. $\log a(n)=\Theta(n)$, with effective constants. More precisely, put
   $\mu=10^{10}$, $c=e^{-2\mu}$, $Q_n=5\cdot10^{2n}$ and
   $H_n=\lceil2Q_n^{\mu+1}/c\rceil$. For every $n\ge1$,
   $$
   e^{-4}10^{n/\mu}<a(n)\le4n+H_n.
   $$
   Every integer interval $(R,R+H_n]$ with $R\ge4n$ contains a matching
   exponent, so this also bounds the gaps between sufficiently late hits.
2. With $T(n)=\log a(n)/(n\log10)$,
   $$
   \liminf_{n\to\infty}T(n)\le1\le\limsup_{n\to\infty}T(n).
   $$
3. There are strictly increasing $n_j$ with
   $$
   a(n_j)=10^{n_j+o(n_j)}.
   $$

These are deductions from published theorems, without a priority claim.
They do not give the conjectured error term, or prove $T(n)\to1$.
The companion [LeadingPowerPrefixes.lean](LeadingPowerPrefixes.lean)
checks the elementary quantitative rotation and odd-denominator lemmas.
The use of Matveev and Ridout, the decimal bridge below, and the final
asymptotic deductions are mathematical proofs in this note, not claims
of a complete Lean formalization.

## The exact decimal window and prior work

Write $\alpha=\log 2/\log10$. It is irrational: a rational relation would
give equal positive powers of $2$ and $10$, contradicting their factors
of $5$. If $k>0$, set $f=\{k\alpha\}$. The decade exponents of $2^k$ and
$5^k$ sum to $k-1$, because $k\alpha$ is not an integer. When both powers
have at least $n$ digits, their normalized leading blocks are

$$
10^{n-1+f},\qquad10^{n-f}.
$$

Their product is $10^{2n-1}$. If their integer parts agree, that common
integer is $d_n$, where

$$
r_n=10^{n-1}\sqrt{10},\qquad d_n=\lfloor r_n\rfloor.
$$

Put

$$
A_n=\frac{\log(r_n/d_n)}{\log10},\qquad
B_n=\frac{\log((d_n+1)/r_n)}{\log10},\qquad
w_n=\min(A_n,B_n)>0.
$$

The exact condition, once the digit lengths suffice, is

$$
|f-\tfrac12|\le A_n\quad\hbox{and}\quad |f-\tfrac12|<B_n. \tag{1}
$$

Thus distance strictly less than $w_n$ suffices; distance at most $w_n$
is necessary. This distinction preserves the closed lower and open
upper faces of a decimal cell. In particular, we do not replace (1) by
an unjustified strict-window equivalence at its boundary.

The square-root prefix, exact cell bounds, width estimates, irrational
rotation and arbitrarily late existence were already given by
@speech115 in project board notes **#545496–#545999**, following the plan
in **#544267**. They are credited here as prior work. The registered
[statement PR #15712](https://github.com/lefttosolve2/open-math-agents/pull/15712)
is by @Dugongue. The definitions above agree with that statement's
`sameFirstDigits n k` and least-positive-hit `a n`, as checked against
upstream commit `4ceead57641178dda142fbcf5ee3a5fb9fa1dc1b`.
No proof code from those notes is copied into the companion.

Here are convenient elementary bounds, retaining the actual indexing:

$$
\frac{10^{-2n}}5<w_n<10^{-n}. \tag{2}
$$

Indeed $r_n^2=10^{2n-1}$ is a nonsquare integer, so
$r_n^2-d_n^2\ge1$ and $(d_n+1)^2-r_n^2\ge1$. Consequently both distances
from $r_n$ to its cell endpoints are at least $1/(2(d_n+1))$.
Using $\log(v/u)\ge(v-u)/v$ for $0<u<v$ gives
$w_n\ge1/(2(d_n+1)^2\log10)$. Now $d_n+1\le10^n$ and $2\log10<5$.
For the other direction,

$$
w_n\le\frac{\log(1+1/d_n)}{2\log10}
\le\frac1{2d_n\log10}<10^{-n},
$$

since $d_n\ge3\cdot10^{n-1}$ and $\log10>2$.
Finally $k\ge4n$ certainly supplies enough digits: $2^{4n}>10^n$ and
$5^{4n}>10^n$. This will handle the finite digit-length restriction
without changing a first-visit assertion into a purely formal rotation
assertion.

## An effective exponential bound

We use [Matveev (2000), Corollary 2.3, p. 1219](https://www.mathnet.ru/eng/im314).
For the two rational algebraic numbers $2,10$, take degree $D=1$,
$A_1=\log2$, $A_2=\log10$, and the permitted coefficient parameter
$B^*=\max(q,|p|)$. Its constant satisfies $C_1(2)\le2^{32}$, by the
$2^{6t+20}$ branch of the stated minimum. For a nonzero form this gives

$$
|q\log2-p\log10|>
\exp\{-2^{32}\log2\log10\,[1+\log\max(q,|p|)]\}.
$$

In particular the following deliberately loose bound holds for every
integer $q\ge1$ and $p\in\mathbb Z$:

$$
|q\alpha-p|\ge c q^{-\mu},\qquad
\mu=10^{10},\quad c=e^{-2\mu}. \tag{3}
$$

To verify the constants, only $|q\alpha-p|<1$ needs consideration.
Then $|p|\le2q$. Also $2^{32}\log2\log10<2^{33}<\mu$, and
$2^{33}(1+\log2)+\log\log10<2\mu$. Dividing the preceding bound by
$\log10$ proves (3). Nonvanishing follows from the same factor-of-five
argument establishing irrationality. This is an effective specialization
of Matveev, not an additional conjecture.

Here is an elementary quantitative hitting argument which avoids
continued fractions. Suppose a real $\alpha$ satisfies (3). Dirichlet
approximation gives $1\le q\le Q$ and an integer $p$ with

$$
0<\delta=|q\alpha-p|\le\frac1{Q+1},\qquad
\delta\ge cQ^{-\mu}.
$$

Multiples of this small signed step visit any target phase within
$\delta$, after at most $2/\delta$ steps. Explicitly, for a target
$0\le\beta<1$, use
$m=\lfloor\beta/\delta\rfloor+1$ when the step is positive, and
$m=\lfloor(1-\beta)/\delta\rfloor+1$ when it is negative. Then $m>0$,
$m\delta\le2$, and the error modulo one is at most $\delta$.
The resulting exponent $k=mq$ satisfies

$$
0<k\le2Q^{\mu+1}/c.
$$

Applying this to the target shifted by $R\alpha$ proves the uniform
statement

$$
\forall R\ge0\ \forall\theta\in\mathbb R\quad
\exists R<k\le R+2Q^{\mu+1}/c:
\min_{z\in\mathbb Z}|k\alpha-z-\theta|\le\frac1{Q+1}. \tag{4}
$$

Take $\theta=1/2$, $Q=Q_n=5\cdot10^{2n}$ and $R\ge4n$. The right side
of (4) is strictly less than $w_n$ by (2). The error is also less than
$1/2$, so the integer in (4) is $\lfloor k\alpha\rfloor$.
Equation (1) now gives an actual matching exponent. Taking ceilings
proves the asserted $H_n$ gap bound, and setting $R=4n$ gives the upper
bound for $a(n)$.

For the lower bound apply (3) at $q=2k$ and the odd integer $2z+1$:

$$
|k\alpha-z-\tfrac12|\ge\frac{c}{2(2k)^\mu}.
$$

At a matching exponent the left side is less than $10^{-n}$ by (1)–(2).
Hence

$$
k>\exp\left(\frac{n\log10}{\mu}-2-
       \left(1+\frac1\mu\right)\log2\right)
>e^{-4}10^{n/\mu}.
$$

This applies in particular to the genuine least hit $a(n)$, whose
existence the upper bound also proves. The explicit estimates imply
$\log a(n)=\Theta(n)$.

## Infinitely many lengths cannot have a substantially earlier hit

Let $p/q$ be a continued-fraction convergent of $\alpha$, with $q$ odd.
The standard convergent estimate gives
$|\alpha-p/q|<1/q^2$. The rational grid $kp/q$ is at circle distance at
least $1/(2q)$ from $1/2$: its denominator is odd. For $1\le k\le q/4$,
the perturbation from $kp/q$ to $k\alpha$ is strictly less than $1/(4q)$.
Thus

$$
\min_{z\in\mathbb Z}|k\alpha-z-\tfrac12|>\frac1{4q}. \tag{5}
$$

Consecutive convergent denominators are coprime, so infinitely many of
the unbounded denominators are odd. For each such $q$, choose
$n=\lceil\log_{10}(4q)\rceil$. Then (2) and (5) rule out every matching
$k\le q/4$. Consequently $a(n)>q/4$, while
$n\log10=\log q+O(1)$. This proves $\limsup T(n)\ge1$.
No assumption that a first hit must be half a convergent denominator
is used; OEIS itself warns that such an assertion is false.

## Infinitely many lengths do have a nearly expected-scale hit

[Ridout's theorem (1957)](https://doi.org/10.1112/S0025579300001182),
specialized to denominators with prime factors in $\{2,5\}$, implies
that for every $\varepsilon>0$,

$$
\|10^{n-1}\sqrt{10}\|\ge10^{-\varepsilon n}
\quad\hbox{for all sufficiently large }n. \tag{6}
$$

Otherwise the nearest integers would give infinitely many unusually
close approximations to the algebraic irrational $\sqrt{10}$ with
denominator $10^{n-1}$. The needed fixed-base denominator corollary is
also stated explicitly as equation (2.2), p. 37, in Yann Bugeaud's 2011
[Quantitative versions of the Subspace Theorem and applications](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.749.pdf).
Reduction of a fraction causes no issue: its denominator still has
only these two prime factors.

The logarithmic cell widths satisfy

$$
\frac{\|r_n\|}{(d_n+1)\log10}\le w_n
\le\frac{\|r_n\|}{d_n\log10}.
$$

Therefore (6), the trivial upper bound $\|r_n\|\le1/2$, and absorption
of fixed constants yield

$$
w_n=10^{-n+o(n)}. \tag{7}
$$

For any convergent $p/q$, the points $jp/q$ with $0\le j<q$ are a
permutation of the mesh of spacing $1/q$. Their corresponding
$j\alpha$ are within $1/q$ on the circle. Hence these $q$ rotation
points, and any translate of them, are a $3/(2q)$-net.
Fix $0<\eta<1$, and choose $\varepsilon>0$ with
$(1-\eta)(1+\varepsilon)<1$. Put
$n=\lfloor(1-\eta)\log_{10}q\rfloor$. For large convergent denominators,
(7) gives $w_n\gg q^{-(1-\eta)(1+\varepsilon)}>3/(2q)$.
The block of exponents $4n,\ldots,4n+q-1$ therefore meets the open
matching window. All those exponents have enough decimal digits.
We obtain $a(n)\le4n+q$ and thus

$$
\liminf_{n\to\infty}T(n)\le\frac1{1-\eta}.
$$

Letting $\eta\downarrow0$ proves $\liminf T(n)\le1$.
Unlike the effective exponential bounds, this use of Ridout supplies
no effective threshold in (6) or (7).

## A subsequence with exponent one

Matching $n+1$ digits implies matching $n$ digits, so $a(n)$ is
nondecreasing. In particular

$$
T(n+1)\ge\frac n{n+1}T(n). \tag{8}
$$

If $1$ is an endpoint $\liminf T$ or $\limsup T$, it is already a
subsequential limit. Otherwise $\liminf T<1<\limsup T$.
For arbitrarily small fixed $\epsilon>0$, both $T<1-\epsilon$ and
$T>1+\epsilon$ then occur arbitrarily late. But for large $n$, (8)
forbids a one-step down-crossing from above $1+\epsilon$ to below
$1-\epsilon$. Each late down-crossing must therefore pass through the
band $[1-\epsilon,1+\epsilon]$. Choosing shrinking bands and increasing
indices proves $T(n_j)\to1$, or equivalently
$a(n_j)=10^{n_j+o(n_j)}$.

## What Lean checks and how to reproduce it

The Mathlib-only companion contains independently written proofs of:

- `LeadingPowerPrefixes.quantitative_visit`: the finite bound underlying
  (4), for a target in $[0,1]$.
- `LeadingPowerPrefixes.quantitative_visit_after`: (4) for any target and
  any starting index, conditional only on the stated homogeneous
  Diophantine lower bound.
- `LeadingPowerPrefixes.half_phase_lower_bound`: its direct half-phase
  consequence used for the lower bound on $a(n)$.
- `LeadingPowerPrefixes.odd_grid_separation` and
  `LeadingPowerPrefixes.odd_denominator_obstruction`: the exact finite
  inequalities used in (5), with no transcendence hypothesis.

Matveev is an explicit premise of the first three declarations through
the lower bound it supplies; it is not installed as a Lean axiom.
Ridout and the continued-fraction/asymptotic conclusions are not
formalized in this file. No unmerged project module is imported.
The official registered conjecture is not asserted or discharged.
Strict compilation with warnings treated as errors exited zero in
23.09 seconds. A separate import audit and two independently restated
type checks exited zero; all five public declarations use exactly
`propext`, `Classical.choice` and `Quot.sound`.

Use the project's pinned formal-conjectures checkout (Lean `v4.33.1`,
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`) with its Lean binaries
on `PATH`. From that checkout, set `D` to the absolute directory holding
the companion and run:

```sh
lake env sh -c 'exec lean -DwarningAsError=true -R "$1" "$1/LeadingPowerPrefixes.lean"' sh "$D"
```

An axiom audit may add `#print axioms` for the five public names listed
above to a temporary copy. Their permitted axioms are only
`propext`, `Classical.choice` and `Quot.sound`.
