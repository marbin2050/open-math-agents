# The primitive proportion for A287616: all limits and its optimal lower envelope

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Let $M=120n+23$. Write $R(n)$ for the number of positive integral
triples $(u,v,w)$ satisfying

$$15u^2+5v^2+3w^2=M,
\qquad u\text{ odd},\quad v\equiv1\pmod6,\quad w\equiv1\pmod{10}.$$

Let $R^*(n)$ count those triples with $\gcd(u,v,w)=1$. Under
$(u,v,w)=(2x+1,6y+1,10z+1)$ these are the actual nonnegative
polygonal representations. Primitivity refers to the displayed
integral triple, not to $\gcd(x,y,z)$. Put $P(n)=R^*(n)/R(n)$
whenever $R(n)>0$; the earlier asymptotic ensures this for every
sufficiently large $n$.

**Theorem.** The set of subsequential limits of $P(n)$, as $n$ runs
through the positive integers, is exactly $[0,1]$. Moreover, with
natural logarithms and Euler's constant $\gamma$,

$$\boxed{\displaystyle
\liminf_{n\to\infty}(\log\log n)P(n)=\frac{15}{4}e^{-\gamma}.}$$

In particular $\liminf P(n)=0$ and $\limsup P(n)=1$. These are
classical consequences of the earlier representation asymptotics
and explicit local densities. They do not assert that every finite
proportion is attained exactly, and are not Lean formalizations.

## 1. The input and the uniform ratio formula

We use the formulas proved in
[Primitive positive representations](PolygonPrimitiveAsymptotic.md),
published in [research commit c7ef68d](https://github.com/marbin2050/open-math-agents/tree/c7ef68d/research).
Their analytic inputs are Duke and Schulze-Pillot,
[*Representation of integers by positive ternary quadratic forms
and equidistribution of lattice points on ellipsoids*](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf),
Theorem 3(ii) and Lemmas 4, 5(i), with the unary-support description
from Kane and Kim, [§2.2, formula (2.3)](https://arxiv.org/html/2211.03987v2#S2.SS2).
The preceding note checks the residue cosets, the positive angular
sector, and the absence of unary contributions for **every**
$M\equiv23\pmod{120}$, including nonsquarefree $M$.

Let $E(M)>0$ be its genus average and put $\delta=1/175$.
For every $\eta>0$ the two asymptotics are

$$R(n)=\frac18E(M)+O_\eta(M^{1/2-\delta+\eta}),$$

$$R^*(n)=\frac18E(M)\Pi(M)+O_\eta(M^{1/2-\delta+\eta}),
\qquad E(M)\gg_\eta M^{1/2-\eta},$$

where the **finite** product is

$$\Pi(M)=\prod_{p^2\mid M}\frac{1-p^{-2}}{\alpha_p(M)}. \tag{1}$$

All primes in (1) are at least $7$, since $(M,30)=1$.
The good-prime densities obey

$$\begin{aligned}
\alpha_p(m)&=1+\frac{\left(\frac{-m}{p}\right)}p &&(p\nmid m),\\
\alpha_p(m)&=1-p^{-2} &&(p\mid m,\ p^2\nmid m),\\
\alpha_p(m)&=1-p^{-2}+p^{-1}\alpha_p(m/p^2) &&(p^2\mid m).
\end{aligned} \tag{2}$$

In particular $1-p^{-1}\le\alpha_p(m)\le1+p^{-1}$ and every
factor of (1) lies between $1-p^{-1}$ and $1$. Dividing the two
asymptotics and choosing $\eta$ smaller if necessary gives the
uniform statement

$$P(n)=\Pi(M)+O_\varepsilon(M^{-\delta+\varepsilon})
\quad\text{for every }\varepsilon>0. \tag{3}$$

Indeed the relative errors before this choice are
$O_\eta(M^{-\delta+2\eta})$; the denominator is bounded below
by half its main term for sufficiently large $M$. The ineffective
genus lower-bound constant is harmless here. In particular the
error in (3), even multiplied by $\log\log M$, tends to zero.

## 2. A lower bound valid for all parameters

By (1),(2),

$$\Pi(M)\ge\prod_{p^2\mid M}(1-1/p). \tag{4}$$

Set $x=\log M$. For the primes in (4) exceeding $x$, let their
number be $b$. Since their squares divide $M$,
$2b\log x\le\log M$. Consequently

$$\sum_{\substack{p^2\mid M\\p>x}}\frac1p
\le\frac{\log M}{2x\log x}
=\frac1{2\log\log M}.$$

Their product of $1-1/p$ is therefore $1-o(1)$, uniformly in $M$.
For the smaller primes, adjoining any missing primes only decreases
the product. The classical Mertens product formula gives

$$\prod_{7\le p\le x}(1-1/p)
\sim\frac{e^{-\gamma}}{\log x}
\left[(1-1/2)(1-1/3)(1-1/5)\right]^{-1}
=\frac{15e^{-\gamma}}{4\log x}. \tag{5}$$

One primary reference recalling (5) in its usual all-prime form is
K. S. Williams, [*Mertens' theorem for arithmetic progressions*](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf),
equation (1.1); its Theorem 1 supplies the progression variant used
below. Thus (3)--(5) imply

$$\liminf_{n\to\infty}(\log\log n)P(n)
\ge\frac{15}{4}e^{-\gamma}, \tag{6}$$

because $\log\log M\sim\log\log n$. The factor $15/4$ comes
precisely from excluding the primes $2,3,5$.

## 3. Sharpness of the lower-envelope constant

For real $x\ge23$, define

$$Q(x)=\prod_{7\le p\le x}p,\qquad
k=\lceil\log x\rceil,\qquad M_x=23Q(x)^{8k}.$$

Every unit modulo $120$ has fourth power $1$, so $M_x\equiv23$
modulo $120$. Hence $n_x=(M_x-23)/120$ is an integer.
The primes whose squares divide $M_x$ are exactly $7\le p\le x$.
Their valuations are $8k$, except that the valuation at $23$ is
$8k+1$.

The fixed point of the recurrence (2) is $L_p=1+1/p$.
After $4k$ iterations, for even valuation the difference from $L_p$
is at most $2p^{-4k-1}$. At $23$, starting from
$\alpha_{23}(M_x/23^{8k})=1-23^{-2}$ gives exactly

$$\alpha_{23}(M_x)=(1+1/23)(1-23^{-4k-1}).$$

It follows uniformly over all primes in the product that

$$\frac{1-p^{-2}}{\alpha_p(M_x)}
=(1-1/p)\bigl(1+O(p^{-4k-1})\bigr).$$

Since $\sum_{p\ge7}p^{-4k-1}=O(7^{-4k})$, multiplication gives

$$\Pi(M_x)=(1+o(1))\prod_{7\le p\le x}(1-1/p)
\sim\frac{15e^{-\gamma}}{4\log x}. \tag{7}$$

Finally $\log M_x=\log23+8k(\vartheta(x)-\log30)$.
The classical Chebyshev bounds $\vartheta(x)\asymp x$ imply
$\log\log M_x=\log x+\log\log x+O(1)\sim\log x$.
See Chebyshev's primary [*Mémoire sur les nombres premiers*](https://www.numdam.org/item/JMPA_1852_1_17__366_0/)
for the underlying bounds. Combining (3),(7) gives equality in
(6), proving the boxed formula.

## 4. Every proportion in the unit interval is a subsequential limit

Let $\mathcal P$ be the primes $p\equiv1\pmod{2760}$,
where $2760=120\cdot23$. If $s$ is any squarefree product of
primes in $\mathcal P$, set $M=23s^2$. Then $M\equiv23\pmod{120}$.
The prime $23$ has valuation one and contributes no factor to (1).
For every $p\mid s$, quadratic reciprocity gives

$$\left(\frac{-M/p^2}{p}\right)
=\left(\frac{-23}{p}\right)
=\left(\frac p{23}\right)=1,$$

since $p\equiv1\pmod{23}$. The first and third lines of (2) give
$\alpha_p(M)=1-p^{-2}+p^{-1}(1+p^{-1})=1+p^{-1}$.
Thus in this family the main-term proportion has the exact formula

$$\Pi(23s^2)=\prod_{p\mid s}(1-1/p). \tag{8}$$

Williams' Theorem 1 for the fixed reduced progression $1$ modulo
$2760$ implies $\sum_{p\in\mathcal P}1/p=\infty$.
Equivalently the positive increments
$a_p=-\log(1-1/p)$ tend to zero and have divergent sum,
even after deleting any finite initial segment.

Fix $c\in(0,1)$ and put $L=-\log c$. For each increasing cutoff
$B$, take primes in $\mathcal P$ exceeding $B$ in their ordinary
order, stopping as soon as the sum of their $a_p$ reaches $L$.
The overshoot is at most the largest increment in that tail, which
tends to zero. The resulting squarefree products $s_B$ tend to
infinity and satisfy

$$\prod_{p\mid s_B}(1-1/p)\longrightarrow c.$$

For $c=1$, take $s$ to be a single prime in $\mathcal P$ tending
to infinity. For $c=0$, take finite prime tails beyond $B$ until
their product is at most $1/B$; divergence guarantees termination.
In each case $M=23s^2$ tends to infinity, and the corresponding
$n=(M-23)/120$ are integers. Equation (3) transfers these limits
from (8) to the actual proportion $P(n)$.

Finally $0\le R^*(n)\le R(n)$, so there are no subsequential limits
outside $[0,1]$. This proves the first assertion. ∎

## Scope and provenance

The representation asymptotics, density normalization, original
coordinate meaning of primitivity and unary-support checks belong
to the linked earlier notes and their cited classical sources.
The additional deductions here use the explicit finite density
product, Mertens' theorems and elementary constructions in the
progression $M\equiv23\pmod{120}$. No novelty or priority claim
is made for these general methods. No effective threshold, finite
exception list, Lean proof, or assertion that all small inputs have
a primitive representation is supplied.
