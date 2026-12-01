# Ordered zeros and positive-density vertical coverage in A286297

Consider [OEIS A286297](https://oeis.org/A286297), introduced by N. J. A.
Sloane in 2017. Row $r\ge0$ has columns $-r,-r+1,\ldots,r$ and is filled
from left to right with the least nonnegative integer absent from the
previous cells in the same row, column, and either diagonal. Write
$V(r,c)$ for the value in its cell.

For a fixed value, its occurrences are nonattacking queens: their row
indices, column indices, and both diagonal coordinates

$$x=r+c,\qquad y=r-c$$

are separately distinct. A value $v$ is forbidden at a cell precisely
when a previous conflicting cell has value $v$. In particular, zero is
placed at the first cell of a row not attacked by an earlier zero, if
such a cell exists. The other values cannot affect this zero-only rule.

**Theorem.** Every nonpositive column contains exactly one zero. The
negative columns receive their zeros in the exact order $-1,-2,-3,\ldots$.
For each $j\ge1$, the zero in column $-j$ occurs in a row at most $39j$.

There is also a result for **every** fixed value $v$. Let $H_v(N)$ be the
number of rows missing $v$ among rows $0,\ldots,N-1$, and let $L_v(N)$ and
$R_v(N)$ count occurrences in strictly negative and strictly positive
columns in these rows. For $N\ge1$,

$$
N^2-1\le39N H_v(N),\tag{1}
$$

$$
H_v(N)\le2L_v(N)+v+1,\qquad H_v(N)\le2R_v(N)+v+1.\tag{2}
$$

Consequently, for each fixed $v$, the set of positive column indices
containing $v$, and the absolute indices of the negative columns containing
$v$, both have lower natural density at least $1/78$.

These are mathematical proofs below. The full column-permutation
conjecture remains open here: positive density does not prove that every
column contains every value. No priority claim is made. The derivations
were prepared for @marbin2050 with Codex assistance.

## Relation to the existing reduction

[PR #153839](https://github.com/lefttosolve2/open-math-agents/pull/153839),
examined at head `64321d2420e6a528e7798e8faaebc410b3143984`, already proves
the **qualitative** existence of arbitrarily late rows missing each fixed
value, as `OMA.GreedyQueens.blank_rows`. It also proves both diagonal
surjectivity results. These facts are credited to that prior contribution;
they are not claimed as new results here. Its
`OMA.GreedyProjection.no_full_rows` uses a finite block/excess argument.
The proof of (1) below instead gives an explicit density bound and is
self-contained. The zero-column argument could also use the prior
qualitative missing-row theorem when no explicit row bound is required.

The official statement's coordinates agree with these: its flattened
index is $r^2+r+c$, and its conflicts are equality of row, column,
$c-r$, or $c+r$. Changing $c-r$ to its negative $y=r-c$ preserves equality.

## A quantitative missing-row bound for any nonattacking placement

Take any nonattacking queens inside the first $N\ge1$ rows. Let their
number be $m$, and put $H=N-m$. There is at most one queen in each row.
Their $x$ and $y$ coordinates are distinct nonnegative integers at most
$2N-2$. Sort these two coordinate lists separately:

$$x_0<\cdots<x_{m-1},\qquad y_0<\cdots<y_{m-1}.$$

Then $x_i,y_i\ge i$. Define

$$D=\sum_{i=0}^{m-1}(x_i+y_i-2i).$$

Using $x+y=2r$ for each queen and the bound on the sum of their distinct
row indices gives

$$
0\le D=2\sum r-m(m-1)
\le N(N-1)-m(m-1)
=H(N+m-1)\le2NH.
$$

Since $x_i+i,y_i+i\le3N$,

$$
Q:=\sum_{i=0}^{m-1}(x_i^2+y_i^2-2i^2)\le3ND\le6N^2H.
$$

Separate sorting does not change any of these sums. In the original
queen coordinates $x^2+y^2=2r^2+2c^2$. The sorted distinct row indices
are at least $0,\ldots,m-1$, so

$$Q=2\sum r^2+2\sum c^2-2\sum_{i=0}^{m-1}i^2\ge2\sum c^2.$$

For completeness, $m$ distinct integer columns satisfy

$$\sum c^2\ge\frac{m(m^2-1)}{12}.$$

For $m=0$ this is immediate. Otherwise sort them as $c_0<\cdots<c_{m-1}$.
Integer spacing gives $c_j-c_i\ge j-i$ for $i<j$. The variance identity
therefore yields

$$
m\sum c_i^2-\left(\sum c_i\right)^2
=\sum_{i<j}(c_j-c_i)^2
\ge\sum_{i<j}(j-i)^2
=\frac{m^2(m^2-1)}{12}.
$$

Dividing by $m$ and discarding the nonnegative square proves the claim.
Combining the bounds on $Q$ now gives

$$m^3-m\le36N^2H.$$

Finally $m=N-H$, $0\le H\le N$, and

$$m^3=N^3-3N^2H+H^2(3N-H)\ge N^3-3N^2H.$$

As $m\le N$, it follows that $N^3-N\le39N^2H$. Divide by $N>0$
to obtain (1). This argument applies to the occurrences of any fixed
value $v$, without using further properties of the greedy rule.

## The no-gap invariant for negative zero columns

Before processing row $r\ge1$, let $k$ count the negative columns already
containing zero. We prove simultaneously:

1. These columns are exactly $-1,-2,\ldots,-k$.
2. Every integer $0\le x<r-k-1$ is an earlier zero's $x$ coordinate.

Initially row 0 contains zero in column 0, so both assertions hold before
row 1 with $k=0$. Importantly, $k+1\le r$: the $k$ negative zeros and
the origin occupy distinct earlier rows. Thus the proposed next column
$c_*=-k-1$ lies in row $r$; the apparent boundary case $r\le k$ cannot
occur once the origin has been processed.

Any cell further left, $c<c_*$, has
$0\le r+c<r-k-1$ and is attacked by an earlier zero by assertion 2.
All negative columns to its right, $-k\le c<0$, are already used.
At $c_*$ the column is unused. Moreover, every earlier zero $(s,d)$ has
$s\le r-1$ and $d\ge-k$, whence

$$s-d\le r-1+k<r+k+1=r-c_*.$$

So its $y$ diagonal is unused too. The cell $c_*$ is therefore available
for zero **if and only if** its $x$ coordinate $r-k-1$ is unused. It is
the unique possible available negative cell. If available, every earlier
cell in the row is attacked, so the greedy rule selects it.

If selected, the new value of $k$ is $k+1$, and the threshold for assertion
2 at row $r+1$ is unchanged. If not selected, the endpoint $r-k-1$ was
already used, so assertion 2 holds with its threshold increased by one.
A zero in a nonnegative column, if any, only adds a used diagonal and
does not alter the negative-column set. This proves both assertions
inductively and proves the claimed order of negative appearances.

For the first $N\ge1$ rows, assertion 2 supplies at least $N-k-1$
distinct occupied $x$ diagonals and hence at least that many zero rows.
Thus

$$H_0(N)\le k+1.$$

Fix $j\ge1$ and take $N=39j+1$. If column $-j$ has not yet received zero,
the no-gap assertion gives $k\le j-1$, so $H_0(N)\le j$. But (1) implies

$$N^2-1\le39N H_0(N)\le39Nj,$$

whereas $N=39j+1$ gives $N^2-1-39Nj=N-1>0$. This contradiction proves
that the zero in column $-j$ occurs by row $N-1=39j$. Column 0 already
contains zero at the origin. Column injectivity makes each zero unique.

## A coverage bound for every value on both sides

Fix $v$ and consider a row $r$ missing $v$. Before this row write $H,L,R$
for the corresponding counts in its $r$ earlier rows, and $m=r-H$ for
the earlier occurrences of $v$.

There are $r$ strictly negative cells. At most $v$ have value less than
$v$, since the row has no repeated value. Every remaining cell has value
greater than $v$, so mex minimality forces a previous conflicting $v$.
There is no $v$ in the current row. The possible old blockers cover at
most $m+2L$ negative cells:

* The $x$ diagonals cover at most $m$ cells, one per old occurrence.
* Old negative columns cover at most $L$ cells.
* A negative cell has $y=r-c>r$. An earlier queen $(s,d)$ with $d\ge0$
  has $s-d\le s<r$, so only the $L$ earlier negative-column queens can
  block these $y$ diagonals, one cell each.

Consequently $r\le v+m+2L$, or $H\le v+2L$. After the empty row,
$H$ increases by one and $L$ is unchanged. At an occupied row $H$ is
unchanged and $L$ cannot decrease. Starting from the empty prefix gives
the first inequality in (2). The same counting works at row 0, where
the set of negative cells is empty.

For strictly positive cells, interchange $x$ with $y$ and $L$ with $R$:
their $x=r+c>r$ can only be blocked by earlier positive-column queens.
This gives the second inequality in (2).

Together (1) and (2) give the explicit finite bounds

$$
N^2-1\le78N L_v(N)+39N(v+1),\qquad
N^2-1\le78N R_v(N)+39N(v+1).
$$

All these occurrences lie in distinct columns with $|c|\le N-1$.
If $A_v^-(N)$ counts the indices $1\le j\le N$ whose column $-j$
contains $v$ anywhere, then $A_v^-(N)\ge L_v(N)$. Hence

$$
\frac{A_v^-(N)}N\ge
\frac1{78}-\frac{v+1}{2N}-\frac1{78N^2}.
$$

The identical estimate holds for positive columns. Taking lower limits
proves the stated lower densities.

## Scope of the zero invariant

For higher values the zero-only greedy rule is unavailable: a cell free
of value $v$ can still receive a smaller value. Indeed, value 2 occurs in
column $-2$ at row 2 before occurring in column $-1$ at row 4, as seen in
the OEIS's displayed rows. Thus the exact negative-column order is a
zero-specific result. The density argument works for every fixed $v$,
but it does not fill the possible gaps and does not settle hypothesis
`H1` or `H2` of the existing R2 reduction.

## Precisely what the Lean companions check

[QueenTriangleMoments.lean](QueenTriangleMoments.lean), frozen at SHA256
`ff57e86c471b8eeaac364325ebe0d2181c7a643a86daa1d819e846cf496e5471`,
checks integer spacing (`index_distance_le`), the sharp lower moment
bound (`sorted_second_moment`), and the arithmetic conversion to (1)
(`hole_bound_of_moment_bounds` and `hole_bound_of_sorted_column`).

[QueenTriangleZeros.lean](QueenTriangleZeros.lean) checks:

* The unique available negative cell under the no-gap and covered-diagonal
  hypotheses (`unique_negative_available`), including the explicit
  criterion that its $x$ diagonal be unused.
* The upper-moment calculation $2\sum c^2\le6N^2H$
  (`upper_moment_of_sorted_diagonals`), given the ordered diagonal bounds,
  the two coordinate-sum identities, and the row-sum bounds stated in its
  signature.
* The arithmetic signed-column bound and the implication $k\ge j$ at
  prefix length $39j+1$.

The actual triangle's induction invariant, extraction and sorting of its
finite coordinate lists, and the mex/blocker cardinality arguments are
proved in the mathematical text above. Their complete bridge from the
upstream `fill`/`V` definitions is **not** claimed as Lean-checked here.
In particular, these abstract companions are not a full formalization of
the zero-column theorem or of the density statements for the actual triangle.

`QueenTriangleZeros.lean` passed the strict source check (exit code 0,
31.313 seconds) and a separate type/axiom audit of its five public lemmas
(exit code 0, 24.969 seconds). The audited dependencies are only the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
Timings are machine-dependent.

Both companions use `import Mathlib` only. The checked environment uses
Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.
From that Mathlib checkout, set `D` to the absolute directory containing
them and check each directly:

```sh
D=/absolute/path/to/research
lake env lean -DwarningAsError=true "$D/QueenTriangleMoments.lean"
lake env lean -DwarningAsError=true "$D/QueenTriangleZeros.lean"
```
