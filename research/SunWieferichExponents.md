# Finite exponent certificates for two Wieferich cases of Sun's conjecture

Contributed by GitHub account **marbin2050**, with assistance from Codex.

This note extends a finite bit-overlap computation reported by **@k-irona**
in [Left to Solve note #518810](https://lefttosolve.com/api/desk/board?problem=oeis-a002893&since=518809).
The associated Newton-polygon reduction and the earlier range through exponent
4096 are credited to that note. No priority claim is made. The new executable
certificate is [SunWieferichExponents.py](SunWieferichExponents.py), which uses
only the Python standard library. The distinction between its arithmetic
conclusion and the polynomial reduction is made explicit below.

## The finite arithmetic statement

For each $p\in\{1093,3511\}$ and every integer $e$ with
$2\le e\le2^{40}$, put $x=p^{e-1}$. Then

$$
x\mathbin{\&}((p-1)x)\ne0,
$$

where $\&$ denotes bitwise AND on nonnegative integers. Thus $x$ and $(p-1)x$
share a binary digit equal to one. The endpoint $e=2^{40}$ is included.
This is a finite statement certified by an exact integer computation, not a
Lean theorem or a statement for unrestricted exponents.

## Relevance to the polynomial conjecture

The [OEIS A002893 entry](https://oeis.org/A002893)
([primary repository record](https://github.com/oeis/oeisdata/blob/be1f1882a0c316427cf44f61580955c85a40effb/seq/A002/A002893.seq))
records Zhi-Wei Sun's 2013 conjecture that

$$
G_n(X)=\sum_{k=0}^n\binom nk^2\binom{2k}{k}X^k
$$

is irreducible over $\mathbb Q$ for every $n\ge1$.
Write $H_n(X)=X^nG_n(1/X)$; this reciprocal polynomial is monic with nonzero
constant coefficient, so irreducibility of $G_n$ and $H_n$ is equivalent.

The prior Newton-polygon argument in note #518810 supplies the following
factor-degree restriction for $n=p^e$, $p=1093,3511$: if $H_n$ is reducible,
the smaller degree of a proper factor is $m=p^{e-1}$, and $m$ must be a binary
submask of $n$. The note reports the normalized $p$-adic residues 1026 and
1271 used in that restriction. **That general factor-degree restriction is
an input to the application here; this executable does not prove it.**

For any $0\le m\le n$, the elementary binary identity

$$
m\text{ is a submask of }n
\quad\Longleftrightarrow\quad m\mathbin{\&}(n-m)=0
$$

follows as follows. If $m$ is a submask, subtracting its set bits from $n$
causes no borrow, and the remaining bits are disjoint from $m$. Conversely,
disjoint summands add without any carry, so $n=m+(n-m)$ contains every set
bit of $m$. In the present application $m=x$ and $n-m=(p-1)x$.
Consequently, **using the stated factor-degree restriction**, the finite
arithmetic certificate rules out reducibility for $2\le e\le2^{40}$.

At $e=1$ the only possible smaller factor degree from that restriction is
one. The script separately verifies that $H_{1093}$ has no root modulo 83
and $H_{3511}$ has no root modulo 103. A rational root of a monic integer
polynomial is an integer and would reduce to a root modulo either prime.
Thus, with the same factor-degree input, the application covers
$1\le e\le2^{40}$ for these two primes. It does not settle Sun's conjecture
or the registered general residual problems.

## Why one discarded prefix certifies many exponents

Fix a depth $L$ and arithmetic precision $K$. Write $i=e-1$, so the required
indices are exactly $0\le i<2^L$. Define

$$
C=v_2(p-1)+v_2(p+1)-1.
$$

Here $C=2$ for 1093 and $C=3$ for 3511. For every $1\le j\le L$ the script
checks by modular exponentiation that

$$
p^{2^j}\equiv1\pmod {2^{j+C}},
\qquad p^{2^j}\not\equiv1\pmod {2^{j+C+1}}.
$$

Only the first congruence is needed for coverage. These are direct finite
checks; the program does not assume an implementation of a general
lifting-the-exponent theorem. Its repeated-squaring values are also checked
against Python's modular `pow` at every depth.

A node at depth $j$ stores $0\le i<2^j$ and
$x\equiv p^i\pmod {2^K}$, representing all indices $I<2^L$ with
$I\equiv i\pmod {2^j}$. Since $I=i+t2^j$ for $t\ge0$, the displayed
congruence shows that the lowest $j+C$ bits of $p^I$, and hence of
$(p-1)p^I$, are fixed throughout this node. An overlap **below bit $j+C$**
therefore rejects its entire residue class. Higher bits are never used to
reject a nonterminal node.

If the node survives, its two children have indices $i$ and $i+2^j$; their
stored powers are $x$ and $x p^{2^j}\pmod {2^K}$. At depth $L$ there is just
one possible index per node. Any overlap among the lowest $K$ bits then
certifies that individual index. An unresolved positive leaf raises a
`RuntimeError`; there is no success-by-default case. The index $i=0$
survives and is deliberately handled by the separate $e=1$ certificate.

All stored residues have at most $K$ bits. Although $(p-1)x$ is formed
without an explicit mask, AND with $x<2^K$ automatically ignores its higher
bits. The full integer $p^i$ is never constructed for a large index.

## Exact coverage checks

Let $V_j$ and $S_j$ be the numbers of visited and surviving nodes at depth
$j$, and let $T$ count positive terminal nodes rejected using additional
bits. The executable verifies

$$
V_1=2,\qquad V_j=2S_{j-1}\ (2\le j\le L),\qquad S_L=T+1,
$$

and the exact partition identity

$$
\sum_{j=1}^L (V_j-S_j)2^{L-j}+T+1=2^L.
$$

The final $1$ is the unique zero-index leaf. Each discarded depth-$j$
prefix accounts for exactly $2^{L-j}$ indices, with no double counting.
The script prints every $V_j,S_j$, the prefix counts, and a histogram of the
lowest overlap bit at the remaining positive leaves. These integer counts
are deterministic; timings are machine dependent. Depth-first traversal
keeps at most $L+1$ pending nodes, instead of storing a growing frontier.

## Separate small checks and reproduction

Before each large run the executable performs all of these checks:

* Trial division verifies that the two bases and their root-test moduli are
  prime; modular exponentiation verifies the Wieferich congruences.
* At each depth $1\le j\le12$, direct enumeration of **every** index
  $0\le i<2^j$ agrees with the surviving prefix nodes and their residues.
* Literal full integer powers verify the overlap for $1\le i\le4095$
  (equivalently $2\le e\le4096$), independently of the large-index pruning.
* Every residue modulo 83 or 103 is tested in the respective monic $H_p$ by
  Horner evaluation. Coefficients are generated from the exact integer
  recurrences for $\binom pk$ and $\binom{2k}k$. The reduced constant
  coefficients are respectively 7 and 51; both root lists are empty.

From a directory containing the script, run:

```console
python SunWieferichExponents.py --depth 32
python SunWieferichExponents.py --depth 40
python -O SunWieferichExponents.py --depth 12
```

The default depth is 32 and default precision is $K=256$. Maximum permitted
depth is 40. The implementation uses explicit runtime guards rather than
`assert`, so `python -O` does not remove its checks. The optimized-mode
depth-12 run passed for both primes. A deliberate insufficient-precision
test, calling `certify(1093, 12, 15)`, correctly stopped at the unresolved
exponent 2049 instead of reporting success.

## Measured results

The completed depth-32 run, at $K=256$, returned exit code 0:

| $p$ | Nodes visited | Prefix-covered indices | Positive leaves checked with extra bits | Maximum leaf witness bit | Peak stack | Seconds |
|---:|---:|---:|---:|---:|---:|---:|
|1093|3,079,968|4,294,167,357|799,938|79|33|3.002|
|3511|569,438|4,294,824,015|143,280|89|33|0.523|

Bit positions are numbered from zero. Each row, plus the single zero leaf,
covers exactly $2^{32}$ indices.

The completed depth-40 run, again at $K=256$, also returned exit code 0:

| $p$ | Nodes visited | Prefix-covered indices | Positive leaves checked with extra bits | Maximum leaf witness bit | Peak stack | Seconds |
|---:|---:|---:|---:|---:|---:|---:|
|1093|87,407,904|1,099,488,937,199|22,690,576|115|41|79.409|
|3511|14,879,838|1,099,507,875,846|3,751,929|96|41|13.901|

For each row, the prefix-covered and terminal-positive counts plus one
equal exactly $2^{40}=1,099,511,627,776$. Total elapsed time including the
small self-checks was 93.555 seconds. A process-memory sample during this
run reported a working set of 13,168,640 bytes; the deterministic stack
bound, rather than a whole-run memory measurement, is the memory guarantee.
There were no unresolved positive leaves at either depth.

For additional reproducibility, the depth-40 survivor counts $S_j$ were:

```text
 j       p=1093       p=3511
 1            1            1
 2            2            1
 3            4            1
 4            6            2
 5            9            3
 6           13            4
 7           22            6
 8           34            9
 9           54           13
10           80           19
11          125           29
12          192           39
13          276           62
14          423           95
15          654          142
16         1016          212
17         1521          317
18         2297          484
19         3485          723
20         5325         1082
21         8094         1640
22        12236         2464
23        18574         3703
24        28242         5513
25        42759         8277
26        64861        12410
27        98717        18619
28       150245        27966
29       228311        42098
30       346326        63395
31       526079        95389
32       799939       143281
33      1216203       215319
34      1846038       324149
35      2803809       487659
36      4260729       733075
37      6472895      1101464
38      9830514      1656677
39     14933841      2493576
40     22690577      3751930
```

Together with $V_1=2$ and $V_j=2S_{j-1}$, these also determine all the
discarded-prefix counts and the total nodes visited.

## Scope and attribution

The finite arithmetic certificate extends @k-irona's previously reported
range; the underlying Newton-polygon restrictions, the even-exponent
obstruction, and the small-modulus $e=1$ argument are prior work credited
above. The script independently reproduces the latter modular tests and
the earlier finite overlap range. This note contains no new proof of the
Newton-polygon reduction, no unrestricted exponent result, no Lean
verification, and no claim of external peer review or novelty.
