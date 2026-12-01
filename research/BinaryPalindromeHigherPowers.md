# Binary palindromes with palindromic higher powers

Write $P(x)$ when the usual binary expansion of the positive integer $x$
is a palindrome. This note supplements
[BinaryPalindromeCases.md](BinaryPalindromeCases.md), in the setting of
[OEIS A367857](https://oeis.org/A367857) and
[MathOverflow question 92397](https://mathoverflow.net/questions/92397/).
It combines elementary inequalities with a reproducible finite certificate.
No priority claim is made.

**Theorem.** For every integer $4\le m\le15$ and every positive integer $x$,

$$P(x)\ \text{and}\ P(x^m)\quad\Longleftrightarrow\quad x=1.$$

The theorem has no bound on $x$. This note does not settle the all-exponent
binary conjecture in A367857.

## Exact windows at every width

Let $x>0$, let $L$ be its binary length, and write

$$Y=x/2^{L-1},\qquad 1\le Y<2.$$

For $w\ge1$, put $D=2^{w-1}$, $r=x\bmod2^w$, and let $R_w(r)$ be the
integer obtained by reversing the **exactly $w$ bits** of $r$, retaining
zero padding. If $P(x)$, then

$$\frac{R_w(r)}D\le Y<\frac{R_w(r)+1}D.\tag{1}$$

When $w\le L$, the reversed suffix is the leading $w$-bit word. When
$w>L$, reversal of the padded word gives $R_w(r)=2^{w-L}x$, so $Y$ equals
the lower endpoint of (1). Thus (1) remains valid even when the chosen
width exceeds the length of $x$. This detail lets the certificate handle
short and long integers uniformly. The same all-width fact is formalized
as `BinaryPalindromeCubeBridge.padded_prefix_window` in
[BinaryPalindromeCubeBridge.lean](BinaryPalindromeCubeBridge.lean).

Fix $m\ge1$. There is a unique $q\in\{0,\ldots,m-1\}$ with

$$2^q\le Y^m<2^{q+1}.$$

This $q$ is fixed for the given $x,m$; it does not depend on $w$.
The normalized leading value of $x^m$ is $Z=Y^m/2^q$.
If $P(x^m)$ as well, apply (1) to $x$ and $x^m$, with

$$v=R_w(r),\qquad u=R_w(r^m\bmod2^w).$$

The following two strict integer inequalities are necessary:

$$
v^m<(u+1)D^{m-1}2^q,\qquad
uD^{m-1}2^q<(v+1)^m.\tag{2}
$$

Both inequalities are strict because each compares an inclusive lower
window endpoint with a strict upper endpoint. No floating-point
approximation or tolerance is used below.

## Two entire residue classes excluded without enumeration

We prove these exclusions for $4\le m\le15$. They justify the only
non-window pruning performed by the program.

### The class $x\equiv1\pmod{512}$, with $x>1$

Let $k=v_2(x-1)\ge9$ and $\delta=2^{-k}\le1/512$.
The first nonzero bit of $x-1$ gives
$x\bmod2^{k+1}=2^k+1$. Reversing this word in (1) gives

$$1+\delta\le Y<1+2\delta.$$

Consequently Bernoulli's inequality yields

$$Y^m\ge(1+\delta)^m\ge1+m\delta>1+2\delta.$$

On the other hand, using $\binom mj\le m^j$ and $2m\delta\le15/256$,

$$
Y^m<(1+2\delta)^m
\le\sum_{j=0}^m(2m\delta)^j
\le\frac1{1-2m\delta}
\le\frac{256}{241}<2.
$$

Thus $q=0$. But $x^m\equiv1\pmod{2^k}$, and the reversed $k$-bit
suffix of a palindromic $x^m$ requires $Y^m<1+2\delta$, a contradiction.
The exception $x=1$ is retained in the theorem. A more general version of
this obstruction is already proved in
[BinaryPalindromeMultiples.lean](BinaryPalindromeMultiples.lean), theorem
`BinaryPalindromeMultiples.not_palindromic_power`; see the earlier note.

### The class $x\equiv-1\pmod{512}$, for odd $m$

Let $k=v_2(x+1)\ge9$ and $\delta=2^{-k}\le1/512$.
Here $x\bmod2^{k+1}=2^k-1$, and (1) gives

$$2-2\delta\le Y<2-\delta.$$

This includes $x=2^k-1$, whose length is less than $k+1$.
Put $e=2-Y$, so $\delta<e\le2\delta\le1/256$, and set $a=1-e/2$.
For $m\le15$, Bernoulli's inequality gives

$$
1<\frac{497}{256}\le2-me\le2a^m<2.
$$

Hence $q=m-1$ and $Z=2a^m$. For the odd exponents used here, $m\ge5$;
since $0<a<1$, we have $Z\le2a^3$. Moreover,

$$
2-2a^3=e\left(3-\frac32e+\frac14e^2\right)>2e>2\delta,
$$

where the first strict inequality follows from $0<e\le1/256$.
Therefore $Z<2-2\delta$. But $m$ odd implies
$x^m\equiv-1\pmod{2^k}$, whose reversed suffix requires
$Z\ge2-2\delta$. This is a contradiction.

For even $m$ the program does **not** remove this residue class: it is
handled by the exact window test (2).

## Finite certificate and proof of completeness

A positive binary palindrome is odd. Start at width 1 with residue $r=1$
and all $q\in\{0,\ldots,m-1\}$. A state consists of a residue and its
remaining possible $q$ values. To increase width $w$ to $w+1$, replace
each residue $r$ by the two possible residues $r$ and $r+2^w$, retaining
only inherited $q$ values satisfying (2) at the new width. The same $q$
must survive at every width; it is never reselected after a failed test.

At width 9 remove $r=1$ using the first exclusion, and also $r=511$ for
odd $m$ using the second. These removals apply to entire congruence
classes of potential roots $x>1$.

Inductively, any hypothetical $x>1$ with $P(x)$ and $P(x^m)$ supplies a
surviving state at every width. Inequality (1) is valid at **all** widths,
including those exceeding its length. Thus an empty frontier at a finite
width excludes every such $x$, not merely roots below $2^w$.
Finally, $x=1$ plainly has both palindromes. This proves the theorem once
the following exact finite computations have been reproduced.

| Exponent $m$ | First empty width | Largest number of residue states after refinement |
|---:|---:|---:|
| 4 | 2664 | 78 |
| 5 | 25 | 6 |
| 6 | 363 | 23 |
| 7 | 163 | 10 |
| 8 | 972 | 11 |
| 9 | 1273 | 97 |
| 10 | 494 | 21 |
| 11 | 6175 | 189 |
| 12 | 1491 | 25 |
| 13 | 486 | 17 |
| 14 | 2069 | 29 |
| 15 | 318 | 16 |

Run the sibling script with Python 3.8+ and no third-party packages:

```sh
python BinaryPalindromeHigherPowers.py
```

[BinaryPalindromeHigherPowers.py](BinaryPalindromeHigherPowers.py) uses
only arbitrary-precision integer arithmetic for bit reversals, modular
powers, and (2). All twelve exponents were reproduced in two successful
runs: the eleven cases other than $m=11$ returned exit code 0 in 15.549
seconds, and $m=11$ returned exit code 0 in 417.153 seconds. That latter
case tested 764,492 inherited residue/$q$ pairs and had at most 189
surviving residue states after refinement. Every empty width independently
agrees with a separate implementation. The full default command can take
several minutes in standard-library Python; runtime is machine-dependent.

As an independent implementation check, the script tests all padded
reversals through width 9 against a bit-by-bit formula, and literally
tests the 510 binary-palindromic roots in $1\le x\le65535$ for each listed
$m$. Only $x=1$ passes. This finite literal check is supplementary; the
unbounded conclusion follows from the frontier argument above.

The script raises an exception if any selected frontier remains nonempty
at the width limit (default 7000). Its checks use explicit exceptions,
not Python `assert`, so optimization cannot disable them. The additional
command

```sh
python -O BinaryPalindromeHigherPowers.py --exponents 5 7 15
```

also returned exit code 0 with the same empty widths. Conversely, imposing
`--max-width 9 --exponents 4` under `python -O` returned exit code 1 with
an explicit unresolved-frontier exception, as required.

## Scope and consequence

For each listed $m$ and every $n\ge1$, the two numbers $3^n$ and $3^{mn}$
cannot both have palindromic binary expansions: apply the theorem with
$x=3^n>1$. This restricts related successful exponents; it does not exclude
an isolated exponent in the original conjecture.

All cases $4\le m\le15$ are proved here by the displayed argument and exact
integer certificate. The case $m=5$ is **additionally kernel-checked in
Lean 4.33.1**, using only the standard axioms `propext`, `Classical.choice`,
and `Quot.sound`. The exact positive-integer theorem is
`BinaryPalindromeFifths.palindrome_fifth_iff` in
[BinaryPalindromeFifths.lean](BinaryPalindromeFifths.lean): for $x>0$,
the `Nat.digits 2` lists of $x$ and $x^5$ are both palindromes if and only
if $x=1$. The same file proves
`BinaryPalindromeFifths.not_palindromes_at_quintuple_exponents`, excluding
simultaneous palindromes $3^n,3^{5n}$ for every positive $n$.
The lifted finite residue certificate and fifth-power window bridge are
proved in [BinaryPalindromeFifthResidues.lean](BinaryPalindromeFifthResidues.lean).
The other higher-power classifications are not claimed as complete Lean
formalizations. There is no claim of external peer review or of novelty.

For reproduction, use the Lean version and pinned Mathlib hash specified in
[the earlier note](BinaryPalindromeCases.md#reproducing-the-formal-companions).
Set `D` to the absolute directory containing these sources, and run from
that Mathlib checkout with its cache available:

```sh
set -e
D=/absolute/path/to/research
for M in BinaryPalindromeMultiples BinaryPalindromeCubes BinaryPalindromeCubeWords BinaryPalindromeCubeBridge BinaryPalindromeFifthResidues
do
  lake env sh -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean -R "$1" -DwarningAsError=true -o "$1/$2.olean" "$1/$2.lean"' sh "$D" "$M"
done
lake env sh -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean -R "$1" -DwarningAsError=true "$1/BinaryPalindromeFifths.lean"' sh "$D"
```

Prepending `D` inside Lake's environment preserves Mathlib's import paths.
The earlier note discusses the separate square and cube results and sources.
