# Exact small cases and elementary restrictions for palindromic bases

For $n\ge1$, let $a(n)$ be the smallest integer base $b\ge2$ in which
$(b+1)^n$ is a palindrome. [OEIS A367857](https://oeis.org/A367857)
conjectures that

$$a(n)=\binom n{\lfloor n/2\rfloor}+1\qquad(n>3).$$

The exact computation below verifies this **full minimum for every
$4\le n\le5000$**. It does not prove the conjecture for all exponents.
The additional arguments give elementary restrictions on any palindromic
instance. No mathematical novelty is claimed.

## Why only finitely many small bases must be searched

Write $c_i=\binom ni$ and $B=\max_i c_i+1$.
In base $B$, the binomial expansion
$(B+1)^n=\sum_{i=0}^n c_iB^i$ is carry-free and symmetric, so $B$ is
a palindromic witness. The maximum is $\binom n{\lfloor n/2\rfloor}$.

Now suppose $(b+1)^n<b^{n+1}$, so the expansion has positions $0,\ldots,n$.
Let $C_i$ be the carry into position $i$, and $d_i$ the digit there:

$$d_i=c_i+C_i-bC_{i+1},\qquad C_0=C_{n+1}=0.$$

All carries are nonnegative. Also $c_0=c_n=1$ and $C_1=0$.
If the digits form a palindrome, the endpoint equality first gives $C_n=0$.
Inductively suppose $C_i=C_{n-i+1}=0$. Since $c_i=c_{n-i}$, equality of
the paired digits gives

$$-bC_{i+1}=C_{n-i}.$$

Both sides can agree only when these two carries vanish. Proceed inward;
every carry is zero. Thus, in this no-overflow range, a palindrome occurs
**if and only if $b>\max_i c_i$**. This is the argument recorded in
[project note #645557](https://lefttosolve.com/api/desk/board?problem=oeis-a367857&since=645556).

For $b\ge n\ge4$, there is no overflow, because

$$\left(1+\frac1b\right)^n
 \le\left(1+\frac1b\right)^b<e<3\le b.$$

The program additionally checks the exact integer inequality
$(n+1)^n<n^{n+1}$ for each covered $n$. Monotonicity of
$(1+1/b)^n$ in $b$ then certifies no overflow for every $b\ge n$,
without a floating-point evaluation of $e$.
Consequently every base smaller than the proposed minimum that could work
lies in $2\le b<n$. This justifies searching the full minimum rather than
an arbitrary truncated base range.

## Reproduction and exact results

[PalindromeBaseSearch.py](PalindromeBaseSearch.py) uses Python's standard
library and arbitrary-precision integers:

```sh
python PalindromeBaseSearch.py --max-n 2000
python PalindromeBaseSearch.py --max-n 5000
```

For each exponent it verifies symmetric binomial coefficients, their maximum,
their sum $2^n$, and the carry-free witness. For each small base it advances
powers by multiplication. Exact no-overflow comparisons discard impossible
pairs; otherwise the leading and trailing digits are compared, followed by
a full mirrored-digit test for survivors. Inner leading zeroes are retained
in that test. There are no floating-point mathematical comparisons.

An independent literal digit-list search checks every base through the first
palindrome for $4\le n\le20$, without using the carry argument or the
leading-digit filter: **376,422 pairs**, all matching the predicted minima.

| Exponent range | Pairs $2\le b<n$ | No-overflow exclusions | Overflow pairs tested | Leading-digit survivors | Smaller witnesses |
|---|---:|---:|---:|---:|---:|
| $4\le n\le2000$ | 1,997,000 | 1,628,654 | 368,346 | 84,290 | 0 |
| $4\le n\le5000$ | 12,492,500 | 10,472,940 | 2,019,560 | 393,647 | 0 |

The recorded runs took 6.406 and 79.956 seconds respectively; timings depend
on the machine. For the larger run only bases $2,\ldots,754$ had any overflow
at all. The remaining bases below 5000 were excluded by exact endpoint
comparisons, not omitted.

The program hashes ASCII rows `n,minimum` followed by a newline, in increasing
order of $n$. Expected SHA256 digests are:

```text
4..2000  cbe3846c9aaa2ba5b910b03f4680bc74f898fe62bd8ae30ffcf56b469a8d4949
4..5000  26cebd6778095b3bce1e18966347ab2589123fb997422498b8d725ef2579da20
```

[Earlier project note #525084](https://lefttosolve.com/api/desk/board?problem=oeis-a367857&since=525083)
recorded searches through $n=700$ for $3\le b<n$, and a separate longer
binary search. The present computation extends the bounded full-minimum
verification, using the no-overflow argument to cover all remaining bases.

## A palindrome must have at least four nonzero digits

For the binary base, a stronger prior result is available:
[Dimitrov–Howe, *Powers of 3 with few nonzero bits and a conjecture of Erdős* (2025)](https://ewhowe.com/papers/paper52.html)
prove that $3^n$ has at most 22 nonzero binary digits exactly when $n\le25$.
The following short argument assumes palindromicity and treats all bases
uniformly; no novelty is claimed for its ingredients or conclusion.

Suppose $n\ge4$ and $(b+1)^n$ is palindromic with at most three nonzero
base-$b$ digits. The units digit, hence also the leading digit, is 1.
Let $k$ be the position of the second nonzero digit, counting from the units
position 0. Palindrome symmetry implies that the leading position is at
most $2k$. Since $(b+1)^n>b^n$, we get

$$n\le2k,\qquad b^k\mid (b+1)^n-1.$$

If an odd prime $p$ divides $b$, the elementary lifting-the-exponent identity
gives
$v_p((b+1)^n-1)=v_p(b)+v_p(n)$. The same identity holds for $p=2$ when
$4\mid b$. Either case implies $2^{k-1}\le n$.
Every $b\ne2$ has one of these two types of prime divisor.
For the exceptional base $b=2$,
$v_2(3^n-1)\le2+v_2(n)$ gives $2^{k-2}\le n$ when $k\ge2$.

Here $n\le2k$ and $n\ge4$ ensure $k\ge2$. In all cases
$2^{k-2}\le n\le2k$, hence $k\le5$ and $n\le10$:
at $k=6$ the left side is already greater than $2k$, and this remains true
as $k$ increases.
Furthermore $k\ge2$ implies $b^2\mid(b+1)^n-1$.
The congruence $(1+b)^n\equiv1+nb\pmod{b^2}$ therefore forces $b\mid n$.
Only $4\le n\le10$, $2\le b\le n$ remain. All 42 such pairs are included
in the independent literal search above, and none is palindromic.
This proves the stated four-nonzero-digit restriction for palindromic
instances. No assertion about $n=3$ is needed.
The tiny remaining check can also be run directly, without the larger search:

```sh
python -B -c "from PalindromeBaseSearch import literal_palindrome as p; assert all(not p((b+1)**n,b) for n in range(4,11) for b in range(2,n+1)); print('42 cases checked')"
```

## A two-digit window within each exponent block

Suppose the two positive exponents $n=qb+r$ and $n+d=qb+s$ give
palindromes, where $0\le r<s<b$ and $d=s-r$.
Set $t=1+1/b$ and $h_n=\lfloor\log_b(t^n)\rfloor$.
The final two digits are $r,1$ in their usual written order, so the first
two are $1,r$. Thus

$$x_n=\frac{b\,t^n}{b^{h_n}}\in[b+r,b+r+1),\qquad
x_{n+d}\in[b+s,b+s+1).$$

The two values of $h$ must agree. Otherwise their monotonicity gives

$$t^d>b\,\frac{b+s}{b+r+1}\ge b,$$

contradicting $d\le b-1$ and $t^{b-1}<b$.
For $b=2$ the latter inequality is $3/2<2$; for $b\ge3$ it follows
from $t^{b-1}<e<3\le b$.
With the same $h$ we have
$(b+r)t^d\le x_{n+d}<b+r+d+1$.
The first three terms of the binomial expansion give

$$ (b+r)t^d\ge b+r+d+\frac{d(2r+d-1)}{2b}.$$

Consequently the two hits in the same block obey the elementary window bound

$$d(2r+d-1)<2b.$$

## Formal and computational scope

The Python file certifies the finite search and binomial witnesses; its
completeness uses the carry argument above. It is not a Lean certificate.

[PalindromeDigitSpacing.lean](PalindromeDigitSpacing.lean) verifies the
quadratic binomial lower bound and the real and natural versions of
$d(2r+d-1)<2b$ from the two normalized window inequalities. Its three lemmas
passed pinned Lean with warnings as errors. The passage from palindromes to
the normalized windows with a common $h$ remains the handwritten argument
above; the formal spacing theorem starts at the window inequalities.

[PalindromeSparseDigits.lean](PalindromeSparseDigits.lean) states
`no_palindrome_of_sparse_bounds`: for $b\ge2$, $n\ge4$, if
$b^k\mid(b+1)^n-1$ and $(b+1)^n<b^{2k+1}$, the actual `Nat.digits` list
is not palindromic. The arithmetic theorem and its 42-case closure passed
pinned Lean with warnings as errors.
The same file also proves the complete digit statement
`PalindromeSparseDigits.exponent_le_three_of_sparse_palindrome`: for
$b\ge2$, if the exact digit list of $(b+1)^n$ is palindromic and has at most
three nonzero entries, then $n\le3$. This includes the digit-structure bridge
and passed pinned Lean with warnings as errors. Thus the four-nonzero-digit
restriction for $n\ge4$ is fully formalized there.

For growing-base density results and their classical sources, see
[PalindromeBases.md](PalindromeBases.md).
