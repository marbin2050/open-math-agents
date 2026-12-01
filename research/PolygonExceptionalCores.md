# A287616: complete exceptional-core census through one billion

Contributed by GitHub account **marbin2050**, with assistance from Codex.

The exact finite census below finds **17 squarefree cores**, with
**22 bad inverse-coset pairs**, or equivalently **88 pairs of a
core and a prime residue class modulo 120**. It covers every core
$m\le10^9$. The largest exceptional core in this interval is
$6983$; there are no others in $6983<m\le10^9$.

This gives an explicit lower bound for the constant in the reviewed
[primitive-distribution paper](PolygonPrimitiveDistribution.md):

$$\kappa\ge K_{10^9},\qquad
4.804903531945<K_{10^9}<4.804903531946.$$

The upper numerical bound here is for the **truncated finite sum**
$K_{10^9}$, not for the full constant $\kappa$.
No assertion is made about exceptional cores larger than $10^9$.

## 1. Exact definitions and the complete table

For a unit $s$ modulo 30 let $R_s(m)$ count positive integral
solutions of

$$15u^2+5v^2+3w^2=m,\qquad
u\text{ odd},\quad v\equiv s\pmod6,\quad w\equiv s\pmod{10}.$$

The exceptional set defined in the preceding paper consists of
pairs $(m,r)$ with $m$ squarefree, $r\in(\mathbb Z/120\mathbb Z)^\times$,
$mr^2\equiv23\pmod{120}$, and $R_{r^{-1}\bmod30}(m)=0$.
The inverse coset concerns the original integral coordinates.

**Finite-census theorem.** For every squarefree $1\le m\le10^9$
and every such compatible $r$, the pair is exceptional if and only
if it is in the following table. Each listed class $r_0$ modulo
30 stands for all four classes $r_0,r_0+30,r_0+60,r_0+90$ modulo
120. The third column states the equivalent bad inverse cosets.

| $m$ | prime classes $r_0\pmod{30}$ | bad inverse cosets $s\pmod{30}$ |
|---:|:---|:---|
| 23 | 11, 19, 29 | 11, 19, 29 |
| 47 | 13, 17, 23 | 7, 17, 23 |
| 143 | 19, 29 | 19, 29 |
| 167 | 23 | 17 |
| 263 | 29 | 29 |
| 383 | 11 | 11 |
| 407 | 17 | 23 |
| 527 | 23 | 17 |
| 623 | 29 | 29 |
| 647 | 13 | 7 |
| 743 | 19 | 19 |
| 1247 | 23 | 17 |
| 1463 | 29 | 29 |
| 1583 | 19 | 19 |
| 2927 | 7 | 13 |
| 4607 | 13 | 7 |
| 6983 | 19 | 19 |

The machine-readable [complete table](PolygonExceptionalCores.json)
spells out all 88 classes modulo 120. An unlisted compatible class
at a core within the cutoff has a positive representation.

There are no other admissible core progressions to examine:
the square of a unit modulo 120 is either $1$ or $49$, so
$mr^2\equiv23$ forces $m\equiv23$ or $47\pmod{120}$.
Each such core has four compatible inverse cosets modulo 30,
and each coset corresponds to four classes modulo 120.

## 2. Why the exact computation covers every core

The standalone [Python checker](PolygonExceptionalCores.py) uses
only the standard library and integer arithmetic. It compresses
the target progression by a factor of 120. For positive odd $u$
and positive $v\equiv1$ or $5\pmod6$,

$$\frac{3u^2+v^2-4}{24}
=\frac{u^2-1}{8}+\frac{v^2-1}{24}. \tag{1}$$

The first summands are the triangular numbers
$i(i+1)/2$, with $u=2i+1$. The second are integers for both
allowed $v$ classes. The checker first forms two exact binary
sumset bitsets $B_1,B_5$: bit $j$ is set if and only if the
right side of (1) equals $j$, with $v$ in the indicated class.
For each allowed $v$, it shifts the triangular-number bitset by
$(v^2-1)/24$ and takes the union, discarding only indices above
the global cutoff. This enumerates every possible binary sum.

For $m=120j+\alpha$, $\alpha=23s^2\bmod120$, a third coordinate
$w\equiv s\pmod{10}$ gives a representation exactly when

$$j-\frac{20+3w^2-\alpha}{120}\in B_{s\bmod6}. \tag{2}$$

The shift is a nonnegative integer for each positive allowed $w$.
Thus (2) is an exact equivalence with the original norm equation,
including positivity and all residue conditions.

For speed the first pass uses $w\le160$ for all cores simultaneously.
This is **not** a truncation of the final test. It leaves 6725
core/coset candidates, of which 6499 are squarefree. Each of those
receives a complete search through every remaining allowed
$w\le\lfloor\sqrt{m/3}\rfloor$, using the exact binary lookup.
This finds 6477 further represented cases and leaves precisely the
22 bad core/coset pairs in the table. Squarefreeness is decided
by exact prime-square divisibility tests.

The largest progression bitset has 8,333,334 bits, about one MiB.
No array indexed by all one billion integers or list of ternary
triples at that height is allocated. The completed run, including
the independent checks below, took 15.458 seconds in the local
Python environment; the runtime is descriptive, not an assumption
used by the argument.

## 3. Independent validation and reproduction

The checker performs two additional tests before writing its output:

1. For **every** admissible squarefree core/coset case $m\le10^6$,
   it independently enumerates the actual positive triples
   $(u,v,w)$, without binary sumsets. All 63,288 cases agree with
   the census. This includes both represented and absent cases.
2. For all 22 reported negative core/coset pairs, it independently
   enumerates $v,w$ completely and tests whether the remaining
   value is $15$ times an odd square, using integer square root.
   It also checks squarefreeness again using all possible square
   divisors, independently of the prime sieve. Every check passes.

All failure tests raise explicit exceptions, so they remain active
when Python assertions are disabled. The program writes no result
file until the checks finish. Output JSON contains the cutoff,
per-coset counts, full residue lists and exact rational enclosures
of the constant below; timing information is excluded from that
file, making its bytes reproducible.

With Python 3.10 or later, from the directory containing the files:

```sh
python PolygonExceptionalCores.py --limit 1000000000 --output PolygonExceptionalCores.json
```

The final run completed with exit code $0$. The JSON SHA256 is
`6ebe59f0afa1f4b6cb62203e7eb649f08af9ea625f316af255e08a75471d6095`.
This is an exact finite computational certificate with a written
coverage proof; it is not a Lean or project-checker verdict.

## 4. An exact finite lower sum for the asymptotic constant

The preceding distribution paper defines

$$\kappa=\frac{2\sqrt{120}}{32}
\sum_{(m,r)\in\mathcal B}\frac1{\sqrt m}.$$

Restricting to the certified table gives the exact algebraic lower sum

$$K_{10^9}=\frac{\sqrt{120}}4
\left(\frac3{\sqrt{23}}+\frac3{\sqrt{47}}+\frac2{\sqrt{143}}
+\sum_{m\in C}\frac1{\sqrt m}\right), \tag{3}$$

where

$$C=\{167,263,383,407,527,623,647,743,1247,1463,1583,2927,4607,6983\}.$$

The factor of four accounts for the four prime classes modulo
120 per inverse coset. In particular $\kappa\ge K_{10^9}$.
To bound (3) without floating-point square roots, set $S=10^{30}$
and for each core use

$$q_m=\operatorname{isqrt}\left(\left\lfloor\frac{120S^2}{m}\right\rfloor\right),
\qquad \frac{q_m}{S}\le\sqrt{120/m}<\frac{q_m+1}{S}.$$

Multiply by the number of bad inverse cosets at $m$, sum, and
divide by four. The checker records the two integer numerators
over the common denominator $4S$, then rounds the displayed
decimal endpoints outward. It certifies

$$4.804903531945<K_{10^9}<4.804903531946.$$

Any exceptional cores beyond the cutoff would add further positive
terms to $\kappa$. The computation supplies no global upper bound
or effective final threshold for that full sum.

## 5. The parameter theorem for every prime in these families

For $M=120n+23$, write $R(n)$ for the original positive-coset
count and $R^*(n)$ for the count with $\gcd(u,v,w)=1$.
Let $m\le10^9$ be squarefree and let $p\ge7$ be **any** prime
with $mp^2\equiv23\pmod{120}$. Put $n=(mp^2-23)/120$.
Then the table gives the exact equivalence

$$\boxed{\displaystyle R^*(n)=R(n)
\quad\Longleftrightarrow\quad
(m,p\bmod120)\text{ belongs to the table}.} \tag{4}$$

There is no bound on $p$ in (4). Indeed $p$ is the only prime
whose square divides $mp^2$. Every imprimitive triple must
therefore be divisible by $p$. Division by $p$ is a bijection
with positive triples of norm $m$ in the inverse coset
$s=p^{-1}\bmod30$. The table decides their absence exactly.
Conversely a representation in that inverse coset multiplies by
$p$ to an imprimitive original-coset representation.

This proof even permits $p\mid m$: its exponent in $mp^2$ is
then three, and $p$ is still the unique squared prime divisor.
The coprimality restriction in the earlier eventual normal form
can therefore be omitted for this fixed-core equivalence.

Equality of the two counts can hold when they are both zero.
Accordingly (4) alone does not assert $R(n)>0$ for every prime
in a listed class. The reviewed analytic positivity theorem
ensures $R(n)>0$ for every sufficiently large parameter. Thus
each listed family gives actual nonempty all-primitive examples
for all sufficiently large primes in its class; its threshold
remains ineffective. The sources and hypotheses for that analytic
input are in the linked companion paper, principally
[Duke--Schulze-Pillot (1990)](https://www.math.ucla.edu/~wdduke/preprints/lattice2.pdf).

The new largest core gives a concrete nonempty example already at
$m=6983$, $p=19$, $n=21007$:

$$15\cdot29^2+5\cdot571^2+3\cdot541^2
=2520863=6983\cdot19^2=120\cdot21007+23.$$

The positive triple $(29,571,541)$ has the required residues and
gcd one. The table and (4) prove that every representation at this
parameter is primitive.

## Scope and comparison with the earlier scan

The earlier distribution note recorded 53 bad pairs observed while
enumerating $n\le20000$, with largest observed core $4607$.
That was a scan of actual parameters and was expressly not a
direct core census. The present computation enumerates every
admissible squarefree core through $10^9$ and every compatible
class, certifies 88 bad pairs, and includes the core $6983$.
Its example $n=21007$ lies just beyond the earlier parameter scan.

The original polygonal problem and previous classical inputs are
credited in the [distribution paper](PolygonPrimitiveDistribution.md),
with primary sources [OEIS A287616](https://oeis.org/A287616) and
[Sun's paper](https://arxiv.org/abs/1502.03056v8).
The finite computation and equivalence (4) require no unproved
analytic estimate. Analytic results are used only for the meaning
of $\kappa$ and eventual nonempty families. No complete census
of the unrestricted finite set $\mathcal B$, effective analytic
threshold, global novelty claim, or full Lean verification is asserted.
