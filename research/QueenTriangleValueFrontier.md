# Value frontiers and effective right-strip coverage in A286297

Use the registered coordinates for [OEIS A286297](https://oeis.org/A286297):
row $r\ge0$ contains $-r\le c\le r$, filled from left to right with the
least nonnegative value absent from earlier conflicting queen cells.
Put $x=r+c$ and $y=r-c$. Occurrences of each fixed value are nonattacking,
so their row, column, $x$, and $y$ coordinates are separately distinct.
The sequence is due to N. J. A. Sloane, with extended data by Alois P. Heinz.
No priority claim is made for the deductions below.

## A quantitative theorem for the other diagonal family

**Theorem.** For every $v,s\ge0$, there is a valid cell on $y=s$ with

$$V(r,r-s)=v,\qquad \lceil s/2\rceil\le r\le39(v+2s).$$

The case $v=s=0$ is the origin. If $v=0$ and $s\ge1$, the upper bound
improves to $39(2s-1)$.

This is a hitting-time bound for a right diagonal, not a result that every
vertical column contains $v$. Qualitative right-diagonal surjectivity is
already proved in [PR #153839](https://github.com/lefttosolve2/open-math-agents/pull/153839),
examined at commit `64321d2420e6a528e7798e8faaebc410b3143984`.
The argument here adds an explicit linear row bound by using the quantitative
missing-row estimate from [the companion note](QueenTriangleZeros.md).

Write $H_v(N)$ for the number of rows before $N$ missing $v$. The finite
nonattacking-placement argument in that note proves, for $N\ge1$,

$$N^2-1\le39N H_v(N).\tag{1}$$

Briefly, for $m=N-H_v(N)$ queens, independently sorted diagonal coordinates
have square excess at most $6N^2H_v(N)$. This dominates twice the column
second moment, while integer spacing gives
$12\sum c^2\ge m(m^2-1)$. Thus $m^3-m\le36N^2H_v(N)$; substituting
$m=N-H_v(N)$ and using $0\le H_v(N)\le N$ gives (1).
The cited note contains the full finite argument. Some of its algebraic
components are Lean-checked; its actual-placement extraction is not being
silently treated as a formal theorem here.

Suppose $v$ is absent from the valid part of $y=s$ in rows before $N$.
Put $h=\lceil s/2\rceil$. At most $h$ blank rows are invalid for this strip.
At a valid blank row $r$, its strip entry is either below or above $v$.
There are at most $v$ rows of the first kind: values on the strip are
distinct, and there are only $v$ smaller values.

In the second kind, mex minimality supplies an earlier conflicting $v$.
It cannot be in the same row, which is blank, or the same $y$ strip, by
the assumed absence. Set $e=r-t>0$ for the earlier row $t$. The remaining
possibilities are exactly:

| Conflict | Earlier cell | Its $y$ coordinate | Possible labels |
|---|---|---|---|
| Column | $(r-e,r-s)$ | $s-e$ | $1\le e\le s$ |
| $x$ diagonal | $(r-e,r-s+e)$ | $s-2e$ | $1\le e\le\lfloor s/2\rfloor$ |

The label bounds follow from the earlier cell's validity, which requires
its $y$ coordinate to be nonnegative. For each fixed label, its earlier
cells as $r$ varies lie on a single $y$ strip and have distinct row
indices. Each such strip contains $v$ at most once. Consequently this
label can explain at most one blank row; counting labels with multiplicity
is a valid upper bound even if one row has several blockers. Therefore

$$H_v(N)\le h+v+s+\lfloor s/2\rfloor=v+2s.\tag{2}$$

For $C=v+2s>0$, take $N=39C+1$. Equations (1) and (2) would imply
$N^2-1\le39NC$, although $N^2-1-39NC=N-1>0$. Hence a hit occurs in a
row at most $N-1=39C$. For $v=0,s\ge1$, the invalid initial rows include
the origin, which is not blank for zero. Replace $h$ by $h-1$ in (2),
and the same proof gives $39(2s-1)$.

## What remains open about negative value frontiers

List the negative occurrences of a fixed value $v$ in chronological order,
and let $m_j$ be the positive magnitude of the column of its $j$th such
occurrence, starting with $j=1$. The proposed stronger bound is

$$m_j\le j+v.\tag{3}$$

The zero case follows from the separately proved exact order of negative
zero columns. For $v>0$, this investigation does **not** prove (3), nor
does it prove all negative columns contain $v$. The zero-only first-free
rule fails for $v>0$: a cell free of earlier $v$ can receive a smaller
value. For example, value 2 appears in column $-2$ at row 2 before
appearing in column $-1$ at row 4, directly in the OEIS initial rows.
An argument restoring the zero invariant must account for such preemptions.
Another tempting shortcut, that the negative count of value 1 always
dominates that of zero, is false: after row 9 the respective counts are
3 and 4. Thus a proof cannot simply order these counts by value.

There is a rigorous weaker chronological bound, already implied by the
companion signed-count estimates:

$$m_j\le r_j\le39(2j+v-1).\tag{4}$$

Indeed, immediately before its row $r_j$, the negative count is $j-1$.
The estimate $H_v(r_j)\le2(j-1)+v+1$ and (1) imply
$r_j^2-1\le39r_j(2j+v-1)$. Since $r_j\ge1$ and $2j+v-1\ge1$ are integers,
$r_j>39(2j+v-1)$ would contradict this inequality. Infinitely many negative
occurrences follow from the existing positive-density bound, so (4)
applies to every $j$.

Even if (3) is proved, it implies only that at most $v$ positive column
magnitudes are permanently omitted. To see this, the first $J$ distinct
selected magnitudes all lie in $[1,J+v]$. Any fixed finite set $S$ of
omitted positive magnitudes also lies in this interval for sufficiently
large $J$. Disjointness gives $J+|S|\le J+v$, or $|S|\le v$.
For $v>0$, the sequence $m_j=j+v$ satisfies (3) and permanently omits
$1,\ldots,v$. It is a counterexample to that inference, **not** a proposed
greedy-triangle counterexample. A further finite-injury argument is needed
to remove every hole; none is claimed here.

## Exact finite checks and formal scope

[QueenTriangleValueFrontier.py](QueenTriangleValueFrontier.py) independently
generates the actual triangle using integer bit masks and exact mex.
It also compares every cell in rows 0 through 32 against a separate set-based
implementation, and checks the first six OEIS rows. Run:

```sh
python QueenTriangleValueFrontier.py --rows 5000 --values 16
```

The completed run checked rows 0 through 5000, inclusive: **25,010,001 cells**.
Every negative occurrence, for every value encountered, satisfied (3).
The maximal observed $m_j-j$ for values 0,1,2,3 was respectively 0,1,2,3.
This is finite evidence only. All 336 pairs $0\le v\le15$, $0\le s\le20$
also had their first strip hit within $39(v+2s)$. The run exited 0 in
92.554 seconds on the author's machine; timings vary.

[QueenTriangleValueFrontier.lean](QueenTriangleValueFrontier.lean) is
Mathlib-only and checks three limited components:

* `omitted_finset_card_le`: the **assumed** chronological frontier bound
  implies the finite omitted-set bound, for an arbitrary injective positive
  integer sequence.
* `right_offstrip_channels`: the exact geometric channel classification in
  the table, stated as integer coordinate hypotheses.
* `right_hit_contradiction`: the final numerical contradiction from (1)
  and (2), with the explicit nondegenerate hypothesis.

It does not prove (3) for `V`, and it is not a full Lean formalization of
the right-strip hitting theorem. The strict source check passed, and a
separate exact-type/axiom audit of all three declarations exited 0 in
28.418 seconds. Their axioms are contained in the standard set
`propext`, `Classical.choice`, `Quot.sound`; there is no `sorryAx`.
Check in the pinned Mathlib environment
(Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`):

```sh
D=/absolute/path/to/research
lake env lean -DwarningAsError=true -R "$D" "$D/QueenTriangleValueFrontier.lean"
```
