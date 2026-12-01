# A three-times-column deadline for the actual greedy queen triangle

For the actual function `OMA.S_oeis_a286297.V`, column `−j` has a unique valid zero, at a row `rⱼ` satisfying

```text
r₁ = 2,              rⱼ ≤ 3j−2  for every j≥2.
```

The statements concern valid cells `|c|≤r`. They are unconditional Lean theorems about this `V`, not conditional theorems about an abstract coloring. They do not assert column surjectivity for other values or for positive columns.

## The improved counting argument

Before row `N`, the checked no-gap frontier records precisely the occupied negative columns `−1,…,−k`, and every diagonal `x=r+c` with `0≤x<N−k−1` is occupied by a previous zero. Assume `N≥k+2` and put `T=N−k−2≥0`. Thus all `T+1` diagonals `0,…,T` are occupied. At most `k+1` of their zeros can have nonpositive column, since the columns `−k,…,0` are distinct. If `q` of these zeros have positive column, then

```text
T ≤ q+k.                                                  (1)
```

On those `q` zeros the three integer coordinates

```text
c,       y=r−c,       T+1−x
```

are each positive and pairwise distinct within their own list. Column and diagonal nonattacking give the injectivity. In particular `y>0`: all valid cells have `y≥0`, and the origin already occupies `y=0`. Each list therefore has sum at least `q(q+1)/2`. Since `x=y+2c`, their weighted sum is

```text
Σ(y+2c+(T+1−x)) = q(T+1) ≥ 2q(q+1).
```

If `q>0`, this gives `T≥2q+1`; together with (1), it gives `T≤2k−1` and `N≤3k+1`. If `q=0`, (1) gives `N≤2k+2`, which implies the same bound when `k≥1`. When `k=0`, necessarily `q=0` and `N≤2`. The case `N<k+2` satisfies these row bounds immediately.

Take `N=3j−1` for `j≥2`. If column `−j` were still missing, the no-gap frontier would have `k≤j−1`, contradicting the preceding bounds. Hence it already has a zero in a row at most `N−1=3j−2`. At prefix `N=3`, the `k=0` bound likewise forces column `−1` to have appeared. Row 1 is excluded by the origin on diagonal `x=0`, so that zero is at row 2. Global column nonattacking gives uniqueness and transfers each existence deadline to any valid zero in that column.

## Checked declarations and dependencies

[QueenTriangleDeadline.lean](QueenTriangleDeadline.lean) proves:

* `packing_bound`: the three-coordinate finite packing inequality.
* `frontier_row_bound`: the actual prefix bounds `k=0 → N≤2` and `k>0 → N≤3k+1`.
* `negative_column_deadline`: existence of an actual zero by row `3j−2`, for `j≥2`.
* `negative_zero_row_le`: the same upper bound for any valid zero in column `−j`.
* `first_negative_zero` and `first_negative_zero_iff`: `V 2 (−1)=0`, and this is its only valid row.

The proof uses [QueenTriangleFrontier.lean](QueenTriangleFrontier.lean), whose frontier and ordering arguments use [QueenTriangleZeros.lean](QueenTriangleZeros.lean), [QueenTriangleActualZeros.lean](QueenTriangleActualZeros.lean), and [QueenTriangleActualEvolution.lean](QueenTriangleActualEvolution.lean). The actual greedy-rule, nonattacking, and qualitative missing-row inputs come from [PR #153839](https://github.com/lefttosolve2/open-math-agents/pull/153839), pinned at commit `64321d2420e6a528e7798e8faaebc410b3143984`. These proof dependencies contain no admitted steps. The official statement module has the project's usual admitted conjecture, but that declaration is not used as a proof term: the final axiom audit contains no `sorryAx`.

The final source passed Lean with `-DwarningAsError=true` (exit 0, 19.064 seconds). A separate rooted expected-type guard checks the four final assertions against the actual `OMA.S_oeis_a286297.V`; that audit also exited 0 (18.086 seconds), and its axiom reports for all six public lemmas contain only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Timings depend on the machine. This is a local Lean check, not an upstream project-checker verdict.

## Minimal reproduction

Use Lean **4.33.1** and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Let `P` be a checkout of the pinned PR commit above, `S` the exact official statement source, `D` the absolute directory holding the five companion sources, and `B` a fresh absolute build directory. The statement is pinned separately: [this source at commit e9db8fc](https://github.com/lefttosolve2/open-math-agents/blob/e9db8fc99398ad27d0022c26c94365a714940c9c/statements/oeis-a286297.lean) is Git blob `43ef4841658e774ba6947baf1fef1ea4bd305653`, SHA256 `52138ba3c6acf7d0fee37b9c3d575a7d5436d44ed8746866d8f29750d1371c07`. The pinned PR commit supplies the reduction, not that statement file. From the pinned Lean/Mathlib project's directory, with its `lean` on `PATH`, run:

```sh
P=/absolute/path/to/pinned-project
S=/absolute/path/to/pristine/oeis-a286297.lean
D=/absolute/path/to/research
B=/absolute/path/to/private-build
mkdir -p "$B/OMAStatements" "$B/OMAReductions"
cp "$S" "$B/OMAStatements/S_oeis_a286297.lean"
cp "$P/reductions/oeis-a286297.R2.lean" "$B/OMAReductions/R_oeis_a286297_R2.lean"
export LEAN_PATH="$B:$(lake env printenv LEAN_PATH)"
lean -R "$B" -o "$B/OMAStatements/S_oeis_a286297.olean" \
  "$B/OMAStatements/S_oeis_a286297.lean"
lean -DwarningAsError=true -R "$B" \
  -o "$B/OMAReductions/R_oeis_a286297_R2.olean" \
  "$B/OMAReductions/R_oeis_a286297_R2.lean"
for name in QueenTriangleZeros QueenTriangleActualZeros \
            QueenTriangleActualEvolution QueenTriangleFrontier QueenTriangleDeadline
do
  lean -DwarningAsError=true -R "$D" -o "$B/$name.olean" "$D/$name.lean"
done
```

The ordinary warning for the admitted official statement is expected on its build; the proof modules are checked strictly. On Windows, use the platform's `;` separator in `LEAN_PATH`. The private build directory must precede project caches, so differently pinned modules cannot shadow these imports. The pinned reduction source used locally has SHA256 `f444a0135e7b0f819cf59c0dd92684dfdf69fe6894a361a5c39a3f990865c93d`.

For a small independent type/axiom check, save the following as `DeadlineAudit.lean` in `B` and compile it with `lean -DwarningAsError=true -R "$B" "$B/DeadlineAudit.lean"`:

```lean
import QueenTriangleDeadline

example : ∀ j : ℕ, 2 ≤ j →
    ∃ r : ℕ, r ≤ 3*j-2 ∧ |-(j : ℤ)| ≤ r ∧
      _root_.OMA.S_oeis_a286297.V r (-(j : ℤ)) = 0 :=
  @_root_.QueenTriangleDeadline.negative_column_deadline

example : _root_.OMA.S_oeis_a286297.V 2 (-1) = 0 :=
  _root_.QueenTriangleDeadline.first_negative_zero

#print axioms QueenTriangleDeadline.negative_column_deadline
#print axioms QueenTriangleDeadline.negative_zero_row_le
#print axioms QueenTriangleDeadline.first_negative_zero
#print axioms QueenTriangleDeadline.first_negative_zero_iff
```
