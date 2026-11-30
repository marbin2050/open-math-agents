# Binary-palindromic powers: a finite search and multiplicative restrictions

Write $P(x)$ when the usual binary expansion of the positive integer $x$
is a palindrome. The binary part of [OEIS A367857](https://oeis.org/A367857)
asks whether $P(3^n)$ can hold for $n\ge4$; see also
[MathOverflow question 92397](https://mathoverflow.net/questions/92397/).

This note records three complementary results:

* A rigorous finite computation finds no such exponent in $4\le n\le10^{10}$.
* If $n>0$ is even and $P(3^n)$, then $P(3^{mn})$ is impossible for
  $2\le m\le2^{v_2(n)}$.
* The only positive integers $x$ for which both $P(x)$ and $P(x^3)$ hold
  are $x=1,3$. Thus $P(3^n)$ and $P(3^{3n})$ cannot both hold when $n\ge2$.

The all-exponent binary conjecture remains open here. No priority claim is
made for these deductions or the certificate-assisted cube proof.

## A complete finite sieve through ten billion

Run the standard-library-only script
[BinaryPalindromeSearch.py](BinaryPalindromeSearch.py), using Python 3.8+:

```sh
python BinaryPalindromeSearch.py --max-n 10000000000
```

The checked range is inclusive. Exponents $4,\ldots,63$ are tested literally.
For the rest, the first filter uses 18 bits and the second uses 64 bits.

| Parameter or result | Value |
|---|---:|
| Suffix period $P=2^{18-2}$ | 65,536 |
| Sorted phase records | 152,588 |
| First-filter candidates | 83,266 |
| 64-bit survivors | 0 |
| Unresolved exponents | 0 |
| First runtime | 31.258 seconds |
| Repeat runtime | 32.749 seconds |
| Measured peak working set | 95.859 MiB |

The independent literal self-check covers $1\le n\le10000$, finding precisely
$n=1,2,3$. It also compares the sieve's candidate sets with literal leading
and trailing bits using widths 8 and 12: the two nonempty sets have sizes
90 and 4, with no extra candidates from interval widening in that check.

The first-filter exponents, sorted and encoded as little-endian unsigned
64-bit integers, have SHA256

```text
eec5f72801f8efc41e34cf52559bf28eef83ec6d4fd9c98b414f26897d17eb12
```

The script's SHA256 is
`33ecab26fbece2f6dab56253cd48fa6ae670461352f3a0acd2609c50486d7222`.
Timing and peak memory are machine-dependent. A separate implementation
using repeated integer squaring to enclose logarithms independently checked
the same range with widths 17 and 72: 166,138 first candidates, zero final
candidates, and the same literal short exceptions. The linked runnable script
uses the 18/64 parameters above.

[Earlier project note #678047](https://lefttosolve.com/api/desk/board?problem=oeis-a367857.R1.H1&since=678046)
records a rigorous search through $10^7$. The present bound is 1000 times
larger. For bounded checks of the full least-base problem, see
[PalindromeBaseCases.md](PalindromeBaseCases.md).

### Why the sieve covers every exponent

Let $\alpha=\log_2 3$. If $3^n$ has at least $w$ bits and its reversed
low-$w$-bit word is $C$, palindromicity requires

$$\{n\alpha\}\in
 [\log_2 C-(w-1),\ \log_2(C+1)-(w-1)).$$

For $w=18$, the exact modular check $3^P\equiv1\pmod{2^w}$ is performed
by the program. Writing $n=r+Pj$, $0\le r<P$, fixes the low word from
$3^r\bmod2^w$. The program sorts all phases corresponding to
$0\le j\le\lfloor10^{10}/P\rfloor$, then uses binary search to enumerate
the necessary leading-word interval for each residue $r$. The endpoint
exponents with $r+Pj>10^{10}$ are explicitly discarded.

To make every exclusion rigorous, use $S=2^{160}$. Directed bounds give

$$A/S\le\alpha\le(A+1)/S,$$

where

```text
A = 2316425289912052156459349012948135070413798762147
```

Thus the exact integer phase $nA\bmod S$ differs from the true phase by a
nonnegative error of at most $n$ fixed-point units, with wraparound allowed.
If $L,U$ outwardly bound the scaled logarithmic endpoints, it is safe to query
the closed circular interval $[L-10^{10},U]$. No boundary is discarded.
The sorted keys are $jPA\bmod S$, shifted for each residue by $rA$.

The program computes logarithms at 80 decimal digits. Python specifies that
[`Decimal.ln`](https://docs.python.org/3.13/library/decimal.html#decimal.Decimal.ln)
is correctly rounded. One unit in the final significant place on either
side therefore encloses the exact logarithm. Divisions and scaling then
round downward for lower bounds and upward for upper bounds. All phase
sorting, interval queries, modular powers, and bit reversals use integers.
No unproved tolerance estimate for a machine `float` is used.

Each of the 83,266 survivors is checked again against its reversed low 64
bits using fresh outward logarithmic windows and its individual error bound
$n$. Every one is excluded. Short exponents were handled literally, so this
proves absence throughout the complete finite range. The program would
explicitly report any unresolved large survivor rather than certify it as
nonpalindromic. This numerical certificate is not a Lean proof.

## A general obstruction to related powers

Suppose $X>1$ is a binary palindrome and $k=v_2(X-1)\ge3$.
Let $e$ be its leading bit position, $Y=X/2^e$, and $\delta=2^{-k}$.
The exact low zero block, reversed to the leading end, gives

$$1+\delta\le Y<1+2\delta.$$

For an integer $2\le m\le2^{k-2}$,

$$Y^m\ge(1+\delta)^m>1+2\delta.$$

Also, using $\binom mj\le m^j$ and $2m\delta\le1/2$,

$$Y^m<(1+2\delta)^m
 \le\sum_{j=0}^m(2m\delta)^j<2.$$

There is therefore no leading-bit overflow when taking this power.
But $X^m\equiv1\pmod{2^k}$, so if $X^m$ were palindromic its normalized
leading value would be less than $1+2\delta$, a contradiction.

For even $n>0$, lifting the exponent gives
$v_2(3^n-1)=v_2(n)+2$. Apply the preceding result to $X=3^n$ to obtain
the second statement in the introduction. Both the arbitrary-$X$ theorem
and this exact `Nat.digits` specialization are kernel-checked in
[BinaryPalindromeMultiples.lean](BinaryPalindromeMultiples.lean); its 13
declarations have only the standard axioms `propext`, `Classical.choice`,
and `Quot.sound`.

As a handwritten corollary, fix an odd positive integer $u$. If two positive
levels $s<t$ both give palindromes $3^{u2^s}$ and $3^{u2^t}$, then
$t>2s$. Otherwise the multiplier $2^{t-s}$ is between 2 and $2^s$ and is
forbidden above. Successive successful positive levels consequently satisfy
$s_j\ge2^j-1$. Among levels $1,\ldots,L$ there are at most
$\lfloor\log_2(L+1)\rfloor$ successes, with at most one additional level 0.
For each fixed odd part this gives $O(\log\log N)$ possible successful
exponents at most $N$.

## Complete classification when both the root and cube are palindromes

For comparison, [Daniel Fischer's 2016 square-analogue proof](https://math.stackexchange.com/questions/1906073/palindromic-numbers-whose-squares-are-palindromic-too)
shows that the only positive binary palindromes with palindromic square are
1 and 3. Simmons's earlier
[*On palindromic squares of non-palindromic numbers* (1972), p. 12](https://oeis.org/A002778/a002778.pdf)
records finite binary data: among $1<N<65000$, only 3 has a palindromic
cube. The following proof handles cubes without a size limit.

Suppose $P(x)$ and $P(x^3)$, with $x>0$. A positive binary palindrome
is odd. If $x<256$, a literal check below gives exactly $x=1,3$.
Otherwise put $\ell=\operatorname{bitlength}(x)$ and
$Y=x/2^{\ell-1}\in[1,2)$.

Take $w=9$, $D=256$, and $r=x\bmod512$. Let
$v=\operatorname{rev}_9(r)$ and
$u=\operatorname{rev}_9(r^3\bmod512)$, reversing words padded to nine bits.
Reversing the low words of the two palindromes gives

$$Y\in[v/D,(v+1)/D),\qquad
 Y^3/2^h\in[u/D,(u+1)/D)$$

for some $h\in\{0,1,2\}$. Intersection requires the strict integer
inequalities

$$v^3<(u+1)D^2 2^h,\qquad uD^2 2^h<(v+1)^3.$$

Checking all 256 odd residues leaves precisely:

| $r$ | $v$ | $u$ | $h$ |
|---:|---:|---:|---:|
| 1 | 256 | 256 | 0 |
| 3 | 384 | 432 | 1 |
| 511 | 511 | 511 | 2 |

Each remaining infinite tail is impossible.

**Residue 1.** Let $k=v_2(x-1)\ge9$ and $\delta=2^{-k}$.
The exact low word through its next set bit gives
$1+\delta\le Y<1+2\delta$. Thus
$1+2\delta<Y^3<2$.
Since $x^3\equiv1\pmod{2^k}$, palindromicity of the cube would require
its mantissa $Y^3$ to be less than $1+2\delta$, a contradiction.

**Residue 3.** Let $k=v_2(x-3)\ge9$ and $\delta=2^{-k}$.
The analogous prefix now gives
$3/2+\delta\le Y<3/2+2\delta$, so $2<Y^3<4$.
The low word of the cube is $27\pmod{2^k}$; since $27=(11011)_2$ is
palindromic, its required mantissa lies in
$[27/16,27/16+2\delta)$. However,

$$Y^3/2\ge27/16+(27/8)\delta>27/16+2\delta.$$

**Residue 511.** Let $k=v_2(x+1)\ge9$ and write $Y=2-e$.
The initial run of ones gives $2^{-k}<e\le2^{1-k}$.
This also covers the Mersenne endpoint $x=2^\ell-1$, when $k=\ell$
and $e=2^{1-k}$. We have $4<Y^3<8$, so the cube's mantissa is

$$Y^3/4=2-e(3-3e/2+e^2/4)<2-2^{1-k},$$

because $e>2^{-k}$ and the bracket exceeds 2 for $e\le1/256$.
But $x^3\equiv-1\pmod{2^k}$ would force its leading $k$ bits all to be
ones, requiring mantissa at least $2-2^{1-k}$. This is the final contradiction.

The small values 1 and 3 do work. Taking $x=3^n>3$ proves the announced
exclusion of simultaneous exponents $n$ and $3n$ for $n\ge2$.

### Exact finite certificate for the cube proof

This standalone block uses integers only. It checks all small roots, all
suffix/leading-window combinations, and the rational endpoints used above.
The three infinite-tail contradictions are the algebraic arguments just given.

```python
def pal(x):
    word = format(x, "b")
    return word == word[::-1]

def rev9(x):
    return int(format(x & 511, "09b")[::-1], 2)

D = 256
survivors = []
for r in range(1, 512, 2):
    v, u = rev9(r), rev9(r**3)
    allowed = [h for h in range(3)
               if v**3 < (u+1)*D**2*2**h
               and u*D**2*2**h < (v+1)**3]
    if allowed:
        survivors.append((r, allowed))
small = [x for x in range(1, 256) if pal(x) and pal(x**3)]
assert survivors == [(1, [0]), (3, [1]), (511, [2])]
assert small == [1, 3]
assert 257**3 < 2*256**3
assert 385**3 < 4*256**3
assert 511**3 > 4*256**3
assert 3*512-3 > 2*512
print(survivors)
print(small)
```

## Formal cube statements

The complete positive-integer classification is formalized in
[BinaryPalindromeCubeBridge.lean](BinaryPalindromeCubeBridge.lean) as
`BinaryPalindromeCubeBridge.palindrome_cube_iff`: the exact `Nat.digits 2`
lists of $x$ and $x^3$ are both palindromic if and only if $x=1$ or $x=3$,
assuming $x>0$. The same file proves
`BinaryPalindromeCubeBridge.not_palindromes_at_triple_exponents`, excluding
simultaneous palindromes at exponents $n$ and $3n$ for $n\ge2$.
It includes the digit-to-window bridge, rather than assuming the leading-word
conditions used in the handwritten proof.

The prerequisites are
[BinaryPalindromeMultiples.lean](BinaryPalindromeMultiples.lean),
[BinaryPalindromeCubes.lean](BinaryPalindromeCubes.lean), and
[BinaryPalindromeCubeWords.lean](BinaryPalindromeCubeWords.lean).
The embedded Python block is an independently executable finite certificate;
the ten-billion-exponent search is not claimed as a Lean computation.

## Reproducing the formal companions

Use Lean `v4.33.1` and the workspace's pinned Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`, with its cache available.
Set `D` to the absolute `research/` directory, then run these commands from
that Mathlib checkout (or the corresponding formal-conjectures checkout):

```sh
set -e
D=/absolute/path/to/research
for M in BinaryPalindromeMultiples BinaryPalindromeCubes BinaryPalindromeCubeWords
do
  lake env sh -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean -R "$1" -DwarningAsError=true -o "$1/$2.olean" "$1/$2.lean"' sh "$D" "$M"
done
lake env sh -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean -R "$1" -DwarningAsError=true "$1/BinaryPalindromeCubeBridge.lean"' sh "$D"
```

The three prerequisite files are
[BinaryPalindromeMultiples.lean](BinaryPalindromeMultiples.lean),
[BinaryPalindromeCubes.lean](BinaryPalindromeCubes.lean), and
[BinaryPalindromeCubeWords.lean](BinaryPalindromeCubeWords.lean).
The final command checks
[BinaryPalindromeCubeBridge.lean](BinaryPalindromeCubeBridge.lean).
Prepending `D` inside Lake's environment preserves Mathlib's import paths.
