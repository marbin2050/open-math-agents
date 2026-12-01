# Continued-fraction parity and the growth of A088995

Let $a(n)$ be [OEIS A088995](https://oeis.org/A088995), with offset $n=1$:
the least positive exponent $k$ for which $2^k$ and $5^k$ both have at
least $n$ decimal digits and their first $n$ digits agree. Put

$$
\alpha=\frac{\log2}{\log10},\qquad
T(n)=\frac{\log a(n)}{n\log10}.
$$

Let $p_i/q_i$ be the principal convergents of the regular continued
fraction of $\alpha$. Ignore the finitely many denominators $q_i\le1$.
Define

$$
L_{\mathrm o}=\limsup_{\substack{i\to\infty\\q_i\ \text{odd}}}
       \frac{\log q_{i+1}}{\log q_i},\qquad
L_{\mathrm e}=\limsup_{\substack{i\to\infty\\q_i\ \text{even}}}
       \frac{\log q_{i+1}}{\log q_i}.
$$

For a parity occurring only finitely often, define its value to be $1$.
Odd denominators necessarily occur infinitely often, since consecutive
denominators are coprime. Both values are finite and at least $1$, by
the finite irrationality measure discussed below.

**Theorem.** For the actual least matching exponents, with their
digit-length conditions retained,

$$
\boxed{\displaystyle\limsup_{n\to\infty}T(n)=L_{\mathrm o},\qquad
       \liminf_{n\to\infty}T(n)=\frac1{L_{\mathrm e}}.} \tag{1}
$$

Consequently, if $\mu(\alpha)$ denotes the usual irrationality exponent,

$$
\boxed{a(n)=10^{n+o(n)}\quad\Longleftrightarrow\quad
       \mu(\log_{10}2)=2.} \tag{2}
$$

Neither assertion evaluates $L_{\mathrm o}$ or $L_{\mathrm e}$, or
establishes $\mu(\log_{10}2)=2$. In particular this does not prove the
OEIS conjecture $\log(a(n)/10^n)=O(\log\log n)$. The theorem is a
classical deduction from continued fractions, Matveev and Ridout;
no priority claim is made. The companion Lean lemma below verifies
the reduction of a sufficiently early hit to an even-denominator
principal convergent, not all of (1) or (2).

## Inputs, provenance and the actual decimal window

The [preceding note](LeadingPowerPrefixes.md) gives the decimal bridge
and its proofs. For completeness, set

$$
r_n=10^{n-1}\sqrt{10},\quad d_n=\lfloor r_n\rfloor,\quad
w_n=\frac1{\log10}\min\left(\log\frac{r_n}{d_n},
                                      \log\frac{d_n+1}{r_n}\right).
$$

For $k>0$ define the distance to the half phase by
$\rho(k)=\min_{z\in\mathbb Z}|k\alpha-z-1/2|$.
The following implications preserve the exact decimal-cell boundaries:

- An actual $n$-digit match implies $\rho(k)\le w_n$.
- If $k\ge4n$ and $\rho(k)<w_n$, it is an actual $n$-digit match.

The first condition can include a closed cell face; every constructed
hit below has a strict margin, so that distinction causes no problem.
The numerical and asymptotic width bounds are

$$
0<w_n<10^{-n},\qquad
\frac{\log(1/w_n)}{n\log10}\longrightarrow1. \tag{3}
$$

The second assertion follows from
[Ridout (1957)](https://doi.org/10.1112/S0025579300001182): rational
approximations to the algebraic irrational $\sqrt{10}$ whose
denominators use only the primes $2,5$ cannot have exponent greater
than $1$. Thus, for each $\varepsilon>0$,
$\|10^{n-1}\sqrt{10}\|\ge10^{-\varepsilon n}$ eventually, and the
logarithmic cell width differs from this distance by a factor
comparable to $10^{-n}$. The exact fixed-base corollary appears in
Yann Bugeaud's [2011 survey, equation (2.2), p. 37](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.749.pdf).

We also use the effective estimate supplied by
[Matveev (2000), Corollary 2.3](https://www.mathnet.ru/eng/im314):
there are constants $c>0$ and $M<\infty$ such that

$$
|q\alpha-p|\ge c q^{-M}\qquad(q\ge1,\ p\in\mathbb Z). \tag{4}
$$

Nonvanishing follows from the multiplicative independence of $2$ and
$10$. The preceding note provides explicit, deliberately loose
choices of $c,M$. Only their existence is needed here.

Project attribution: @sarrazola's note **#486666** already identified
Diophantine approximation and continued-fraction growth as the
quantitative obstacle. @speech115's notes **#545496–#545999** supplied
the square-root prefix, exact cell bounds and arbitrarily late hits;
the registered statement is by @Dugongue. These are inherited inputs.
The parity formulas above refine that framework; they are not being
presented as a new proof of its existing qualitative consequences.
Robert Munafo's [The 32 and 3125 Property](https://mrob.com/pub/seq/a088995.html)
documents earlier work on the sequence and the earlier Torsten Sillke
puzzle. The connection to leading $\sqrt{10}$ prefixes predates these
project notes.

Parity-restricted Diophantine approximation has an established
literature. In particular Dong Han Kim, Seul Bee Lee and Lingmin Liao,
[Diophantine approximation by rational numbers of certain parity types](https://doi.org/10.1112/mtk.12285),
Mathematika **71** (2025), e12285 (first online October 2024), study
odd/odd, even/odd and odd/even reduced approximants. Their
[author preprint](https://arxiv.org/abs/2403.12341) also explains why
parity-constrained best approximants need not all be ordinary principal
convergents. We use Legendre's stronger small-error criterion only
where it applies; we do not assert that every first matching exponent
is half a principal-convergent denominator.

## Continued-fraction estimates and two finite mechanisms

Write $q=q_i$, $Q=q_{i+1}$ and $p=p_i$. We use the standard estimates

$$
\frac1{q+Q}<|q\alpha-p|<\frac1Q,
\qquad \left|\alpha-\frac pq\right|<\frac1{qQ},
\qquad \gcd(p,q)=1. \tag{5}
$$

By (4)–(5),

$$
Q<c^{-1}q^M. \tag{6}
$$

In particular $q/\log Q\to\infty$. This will ensure sufficient decimal
digits when the candidate exponent is $q/2$.
The following two mechanisms distinguish the parities.

**Odd denominator obstruction.** If $q$ is odd, every rational grid
point $kp/q$ is at circle distance at least $1/(2q)$ from $1/2$.
For every positive integer $k\le Q/4$, (5) gives a perturbation
strictly less than $k/(qQ)\le1/(4q)$. Therefore

$$
q\text{ odd},\quad1\le k\le Q/4
\quad\Longrightarrow\quad \rho(k)>\frac1{4q}. \tag{7}
$$

The bound is $Q/4$, not merely $q/4$. The rational grid separation
holds for all $k$, including $k>q$.

**Even denominator hit.** If $q$ is even, $p$ is odd. The positive
integer $k=q/2$ satisfies

$$
\rho(q/2)\le\frac12|q\alpha-p|<\frac1{2Q}. \tag{8}
$$

We will separately check $q/2\ge4n$ whenever (8) is used for an
$n$-digit match.

One further general fact is useful. For any convergent denominator
$D$, the points $j\alpha$, $0\le j<D$, are a $3/(2D)$-net of the circle:
the corresponding reduced rational mesh has spacing $1/D$, and each
of its points moves by less than $1/D$. The same is true of any
translated block of $D$ consecutive exponents. Thus

$$
D\ge2/w\quad\Longrightarrow\quad
\text{every such block has a point within }3w/4<w
\text{ of any given target}. \tag{9}
$$

## The upper limit equals the odd-denominator exponent

For the lower bound, take the unbounded odd convergent denominators
$q$, with successor $Q$, and choose

$$
n(q)=\lceil\log_{10}(4q)\rceil+1.
$$

Then $w_{n(q)}<10^{-n(q)}<1/(4q)$. Equation (7) excludes every actual
match with $k\le Q/4$, so $a(n(q))>Q/4$. Since
$n(q)\log10=\log q+O(1)$, taking a subsequence realizing the defining
limsup gives

$$
\limsup_n T(n)\ge L_{\mathrm o}. \tag{10}
$$

For the reverse inequality, fix $\varepsilon>0$. For every sufficiently
large odd $q=q_i$,
$Q\le q^{L_{\mathrm o}+\varepsilon}$. At a large prefix length $n$,
choose consecutive denominators with

$$
q<2/w_n\le Q.
$$

They tend to infinity as $n$ does. If $q$ is odd, apply (9) with
$D=Q$ to the exponent block beginning at $4n$. It gives an actual hit
and

$$
a(n)\le4n+Q\le4n+(2/w_n)^{L_{\mathrm o}+\varepsilon}.
$$

If $q$ is even, (8) gives error less than $1/(2Q)\le w_n/4$ at
$k=q/2$. This candidate has enough digits: (3), $2/w_n\le Q$ and (6)
give $n=O(\log Q)=O(\log q)$, hence $q/2\ge4n$ eventually.
Thus in this case $a(n)\le q/2<1/w_n$.

Divide the two bounds by the scale $n\log10$ after taking logarithms,
use (3) and $L_{\mathrm o}\ge1$, and let $\varepsilon\downarrow0$.
Together with (10), this proves the first equality in (1), including
the case $L_{\mathrm o}=1$.

## The lower limit equals the reciprocal even-denominator exponent

First, a small hit forces the relevant parity of a convergent. Let
$k=a(n)$ and choose $z$ with $|k\alpha-z-1/2|\le w_n$.
If $8kw_n\ge1$, then

$$
\log k\ge\log(1/w_n)-\log8, \tag{11}
$$

which already gives a normalized lower bound tending to $1$.
Otherwise reduce

$$
\frac{2z+1}{2k}=\frac pq
$$

to lowest terms with $q>0$. The canceled common divisor is odd,
so $q$ is still even and $q\le2k$. Moreover

$$
\left|\alpha-\frac pq\right|
\le\frac{w_n}{k}<\frac1{8k^2}\le\frac1{2q^2}.
$$

Legendre's theorem makes $p/q$ a principal convergent. Its successor
denominator $Q$ satisfies, by (5),

$$
\frac1{q+Q}<|q\alpha-p|\le2w_n. \tag{12}
$$

These $q$ tend to infinity as $n$ does in this case. Indeed a bounded
set of denominators gives only finitely many rationals in a bounded
neighborhood of $\alpha$, and their nonzero values $|q\alpha-p|$ have
a positive minimum, contrary to (12) and $w_n\to0$.

If there are infinitely many even convergent denominators, their
definition gives $Q\le q^{L_{\mathrm e}+\varepsilon}$ eventually.
Since $Q>q$, (12) implies $Q>1/(4w_n)$. Hence

$$
2k\ge q>(4w_n)^{-1/(L_{\mathrm e}+\varepsilon)}.
$$

Combining this with (11), (3) and $L_{\mathrm e}\ge1$, then letting
$\varepsilon\downarrow0$, proves

$$
\liminf_n T(n)\ge1/L_{\mathrm e}. \tag{13}
$$

If only finitely many even denominators occur, the small-hit case is
impossible for all sufficiently large $n$, by the same positive-minimum
argument. Then (11) gives $\liminf T\ge1=1/L_{\mathrm e}$.

For the matching upper bound when $L_{\mathrm e}>1$, choose even
denominators $q$ with
$\log Q/\log q\to L_{\mathrm e}$. Fix $0<\eta<1$ and put

$$
n=\lfloor(1-\eta)\log_{10}Q\rfloor.
$$

Choose a sufficiently small $\varepsilon>0$ with
$(1-\eta)(1+\varepsilon)<1$. By (3), eventually
$w_n\ge10^{-(1+\varepsilon)n}\ge
Q^{-(1-\eta)(1+\varepsilon)}$, so $1/(2Q)<w_n$.
Also (6) gives $q/2\ge4n$ eventually. Thus (8) is an actual match and
$a(n)\le q/2$. It follows that

$$
\liminf_n T(n)\le\frac1{(1-\eta)L_{\mathrm e}}.
$$

Let $\eta\downarrow0$ and combine with (13).

For $L_{\mathrm e}=1$, including a finite even subsequence, use the
unconditional baseline $\liminf T\le1$. It follows directly from (3)
and the general net (9): for unbounded convergent denominators $D$,
choose $n=\lfloor(1-\eta)\log_{10}D\rfloor$ and a block of $D$
exponents beginning at $4n$. Its error is $<w_n$ for large $D$, so
$a(n)\le4n+D$. Letting $\eta\downarrow0$ proves the baseline and
completes every case of the second equality in (1).

## Irrationality exponent and the finer OEIS requirement

The usual continued-fraction formula is

$$
\mu(\alpha)=1+\limsup_i\frac{\log q_{i+1}}{\log q_i}
             =1+\max(L_{\mathrm o},L_{\mathrm e}). \tag{14}
$$

For a published statement see, for example, Andrew N. W. Hone and
Juan Luis Varona, [Continued fractions for strong Engel series and
Lüroth series with signs, equation (4.1)](https://kar.kent.ac.uk/89769/1/2005.14590.pdf).
Formula (14) also follows immediately from (5) and Legendre's theorem:
all rational approximations with exponent strictly greater than $2$
are eventually convergents, and (5) reads their exponent from $q,Q$.

Since both parity values are at least $1$, (1) and (14) give (2).
Thus even the leading-exponent statement $T(n)\to1$ already contains
the assertion $\mu(\log_{10}2)=2$, whose truth is not established here.

The original OEIS conjecture imposes a more specific necessary bound.
Its upper half gives, for some constant $C\ge0$ and all large $n$,

$$
a(n)\ll10^n(\log n)^C.
$$

Apply (7) at the same $n(q)=\lceil\log_{10}(4q)\rceil+1$ for every
large odd convergent denominator. Since $10^{n(q)}\le400q$ and
$\log n(q)\asymp\log\log q$, it follows that

$$
\boxed{\displaystyle
\frac{q_{i+1}}{q_i}\ll(\log\log q_i)^C
\quad\text{along all sufficiently large odd }q_i.} \tag{15}
$$

This is a necessary condition, not an equivalence with the full
conjecture. In particular the $o(n)$ conclusion in (2) does not by
itself supply the $O(\log\log n)$ error, nor does Ridout provide an
effective decimal-boundary threshold of that strength.

## Lean scope and reproduction

[LeadingPowerParity.lean](LeadingPowerParity.lean) is Mathlib-only and
checks the delicate rational-reduction step used in (12):
`LeadingPowerParity.early_half_hit_is_even_convergent` states that a
positive $k$ with $|k\alpha-z-1/2|\le w$ and $8kw<1$ supplies a
principal convergent of even reduced denominator at most $2k$ and
value $(z+1/2)/k$. It uses Mathlib's Legendre theorem. No hypothesis
about $\mu(\alpha)$, Matveev or Ridout occurs in this lemma.
The asymptotic equalities (1)–(2) and the original decimal definitions
are not formalized by this file. Strict compilation with warnings as
errors exited zero in 23.21 seconds. A separate compilation from
standard input, with an axiom audit appended, exited zero in 22.80
seconds; the lemma uses only `propext`, `Classical.choice` and
`Quot.sound`.

In the pinned formal-conjectures/Mathlib environment (Lean `v4.33.1`,
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`), with Lean on
`PATH`, set `D` to the absolute directory holding the source. From the
formal-conjectures checkout run:

```sh
lake env sh -c 'exec lean -DwarningAsError=true -R "$1" "$1/LeadingPowerParity.lean"' sh "$D"
```
