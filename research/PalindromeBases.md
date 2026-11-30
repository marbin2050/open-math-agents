# Growing lower bounds for the least palindromic base

Let `a(n)` be the least integer base `b ≥ 2` for which the base-`b`
expansion of `(b+1)^n` is a palindrome, as in
[OEIS A367857](https://oeis.org/A367857). All logarithms below are natural.

**Result.** There is an absolute constant `c > 0` such that, with
`Y(X) = exp(c (log X)^(1/3))`, one has

$$
\#\{1\le n\le X:a(n)\le Y(X)\}=o(X).
$$

Consequently, outside a set of natural density zero,
`a(n) > exp(c (log n)^(1/3))`. In particular, for every fixed
`0 < δ < 1/3`, each of the weaker bounds
`a(n) > exp((log n)^δ)` and `a(n) > (log n)^δ` holds outside a
set of natural density zero. These are almost-everywhere statements;
they do not rule out an isolated later binary-palindromic power of three
or prove the exact OEIS conjecture.

## Existence of the minimum

For every fixed `n`, take any integer `b > 2^n`. Every binomial coefficient
`binomial(n,j)` is at most `2^n`, so the binomial expansion

$$
(b+1)^n=\sum_{j=0}^n\binom nj b^j
$$

is carry-free. Its coefficients are symmetric and its endpoints are `1`.
Thus it is a palindromic base-`b` expansion. The set defining `a(n)` is
nonempty, and its least element is attained.

## Three matching digits

Fix `b ≥ 2` and put `T = 2b²`. The binomial theorem gives

$$
(b+1)^T\equiv 1+Tb+\binom T2b^2\equiv1\pmod {b^3}.
$$

Indeed, `Tb = 2b³` and `binomial(T,2) = b²(2b²−1)`;
all higher terms are multiples of `b³`. Hence the last three base-`b`
digits of `(b+1)^n` are fixed on each progression `n ≡ r (mod T)`.
The last digit is always `1`. For `n ≥ 2`, the number has at least
three digits, since `(b+1)^n > b²`.

On a fixed progression the palindrome condition therefore prescribes a
single leading three-digit integer `C` (or allows no such word), with
`b² ≤ C < 2b²`. Writing `α_b = log(b+1)/log b`, this implies

$$
\{n\alpha_b\}\in
I_C=\left[\frac{\log(C/b^2)}{\log b},
          \frac{\log((C+1)/b^2)}{\log b}\right).
$$

There is no wraparound: both endpoints lie in `[0,1]`, including for
`b = 2`. The interval length satisfies

$$
|I_C|=\frac{\log(1+1/C)}{\log b}
\le\frac1{b^2\log b}.
$$

The numbers `b` and `b+1` are multiplicatively independent: equality of
positive powers would contradict coprimality. In particular `α_b` and
`Tα_b` are irrational.

## Uniform small divisors

We use the following direct specialization of Matveev's lower bound:
for integers `b ≥ 2`, `u ≥ 1`, and `j`, if
`Λ = u log(b+1) − j log b ≠ 0`, then

$$
|\Lambda|>
\exp\bigl(-K\log(b+1)\log b\,[1+\log\max(1,u,|j|)]\bigr),
$$

where `K` is an absolute constant. This follows from
[Matveev (2000), Corollary 2.3, pp. 1218–1219](https://www.mathnet.ru/php/archive.phtml?jrnid=im&option_lang=eng&paperid=314&wshow=paper),
taking two positive rational algebraic numbers, degree `D = 1`,
`A₁ = log(b+1)`, `A₂ = log b`, and the permitted coefficient parameter
`B* = max(u,|j|)`. The required lower bound `0.16` for the heights is
automatic. We only use the existence of an absolute constant.

Let `Y ≥ 2`, `H = floor(Y²)`, `2 ≤ b ≤ Y`, and `1 ≤ h ≤ H`.
Choose `j` nearest to `hTα_b`. Since `1 < α_b < 2`, one has
`1 ≤ j ≤ 2hT`, so `max(hT,j) ≤ 4Y⁴`. Multiplicative independence
ensures that the corresponding linear form is nonzero. Dividing its
lower bound by `log b`, and enlarging an absolute constant if necessary,
gives the uniform estimate

$$
\|hT\alpha_b\|\ge
\exp\bigl(-C_0[\log(2Y)]^3\bigr)=E(Y)^{-1}.
$$

Here `‖·‖` denotes distance to the nearest integer. The factor `log b`
lost on division is absorbed into the displayed cubic logarithm.

## Counting with every progression factor retained

For any interval `I ⊆ [0,1]`, any starting phase `β`, and any positive
integer `M`, the Erdős–Turán inequality and the finite geometric-sum
bound give

$$
\#\{0\le m<M:\{\beta+mT\alpha_b\}\in I\}
\le M|I|+O\left(\frac M H+
 \sum_{h=1}^H\frac1h\min\{M,\|hT\alpha_b\|^{-1}\}\right).
$$

The implied constant is absolute. In particular the error is
`O(M/H + E(Y) log(2H))`, uniformly in the starting phase.
This version is valid also for `M < H`; alternatively empty or short
progressions can be bounded directly.

Let `P_b(X)` count positive exponents `n ≤ X` producing a palindrome
in base `b`. Split these exponents into all `T = 2b²` progressions.
Their lengths sum to `floor(X)`. At most the exponent `n = 1` needs
separate treatment. Summing the preceding inequality yields

$$
P_b(X)\le\frac{X}{b^2\log b}
 +O\left(1+\frac XH+b^2E(Y)\log(2H)\right).
$$

Thus for any fixed integer `B ≥ 2`, the number of exponents with a
palindromic base between `B+1` and `Y` is at most

$$
X\sum_{b>B}\frac1{b^2\log b}
 +O\left(Y+\frac{XY}{H}+Y^3E(Y)\log(2H)\right).
\tag{1}
$$

This is a union bound: an exponent admitting several bases is counted
several times on the right, which is harmless. No independence of
different bases or digit blocks is assumed.

Choose a fixed `c > 0` small enough that `C₀c³ < 1/2`, and set
`Y = exp(c (log X)^(1/3))`. Then `H = floor(Y²)`,
`Y + XY/H = o(X)`, and

$$
\log\bigl(Y^3E(Y)\log(2H)\bigr)
 = C_0c^3\log X+O((\log X)^{2/3})<\tfrac34\log X
$$

for sufficiently large `X`. The error in (1) is therefore `o(X)`.

## The finitely many small bases

For completeness, the required fixed-base zero-density fact has a short
proof in this special setting. Fix `b` and an arbitrary positive digit
length `s`. Since `gcd(b+1,b^s) = 1`, Euler's theorem supplies a finite
period for `(b+1)^n mod b^s`. In each exponent progression, palindromicity
fixes one leading `s`-digit word or allows none. Its first digit is `1`,
and its logarithmic interval has length at most
`1/(b^(s−1) log b)`. Exclude finitely many powers with fewer than `s`
digits. Equidistribution of the irrational rotation on each of the
finitely many progressions bounds the upper density by this same
quantity. Letting `s` tend to infinity proves density zero.

The union over `2 ≤ b ≤ B` consequently has density zero. Divide (1)
by `X`, take the upper limit as `X` tends to infinity, and then let
`B` tend to infinity. The convergent series on the right has tails
tending to zero. This proves the stated result, including the cutoff
depending on `X`, which is stronger than the claimed cutoff at each `n`.

## Elementary weaker version

Matveev can be omitted if only `Y = (log X)^δ`, `0 < δ < 1/3`, is
desired. Take `H = floor(Y^(1+ε))` with `(3+ε)δ < 1`.
For `u = hT` and nearest `j`, the distinct positive integers
`(b+1)^u` and `b^j` differ by at least one. The mean value theorem for
the logarithm gives

$$
\|u\alpha_b\|\ge
\frac1{\sqrt b\,\log b\,(b+1)^u}.
$$

Indeed `|u log(b+1)−j log b| ≤ (log b)/2`, so the larger of these
integers is at most `sqrt(b) (b+1)^u`. Thus the inverse small divisor is
`exp(O(HY² log(2Y))) = X^(o(1))`. In (1), use this estimate and the
new `H`; the errors are `O(X/Y^ε + X^(o(1))) = o(X)`.
The same small-base argument completes the elementary variant.

## Prior work and formal scope

Fixed-base sparsity is classical. Hernández Hernández and Luca,
[Palindromic powers (2006), p. 82](https://revistas.unal.edu.co/index.php/recolma/article/view/94705),
explicitly cite Luca's theorem on p. 222 of *Palindromes in Lucas
sequences*, Monatsh. Math. 138 (2003), 209–223, for density zero of
palindromic powers of a fixed integer. Their own theorem concerns the
first nonpalindromic exponent; their proof uses discrepancy and
Matveev's estimate. The argument above keeps the parameters uniform
while summing over growing bases. No priority claim is made for this
application of those classical tools.

The public root board note `#525084` records the binary obstruction and
earlier finite searches. Child note `#679581` gives a checked binary
spacing bound. Both were read on 2026-11-30 using the public
[root board](https://lefttosolve.com/api/desk/board?problem=oeis-a367857)
and [binary-step board](https://lefttosolve.com/api/desk/board?problem=oeis-a367857.R1.H1).
Neither note asserts the growing-base result proved here.

The companion [PalindromeBases.lean](PalindromeBases.lean) formalizes
the truncated binomial identity, the uniform period `2b²` modulo `b³`,
and the necessary relation between a palindrome's leading block and
its reversed low-digit block, using Mathlib's exact `Nat.digits`.
It does not formalize Matveev, discrepancy, equidistribution, the
nonemptiness argument, or the density theorem. The standalone file and
an audit copy with independently stated period and leading-block type
checks both compiled with exit code zero on pinned Lean `v4.33.1`,
using `-DwarningAsError=true`. All eight declarations were audited:
their axioms are subsets of `propext`, `Classical.choice`, and
`Quot.sound`; none uses `sorryAx` or `native_decide`.
