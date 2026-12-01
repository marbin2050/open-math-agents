# Exact A038771 indices151 through155

This package proves five more exact values of the official
`OeisA38771.a`, together with the original semiprime predicate:

| $n$ | Next prime $p_n$ | Exact $a(n)$ | Factorization |
|---:|---:|---:|---|
| 151 | 881 | 898343 | $929\cdot967$ |
| 152 | 883 | 891127 | $941\cdot947$ |
| 153 | 887 | 822649 | $907^2$ |
| 154 | 907 | 870473 | $929\cdot937$ |
| 155 | 911 | 930131 | $911\cdot1021$ |

Here $p_0=2,p_1=3,\ldots$, and $a(n)$ is the least composite $c>1$ such
that $c+\prod_{i<n}p_i$ is prime. The entry source
[PrimorialRange151To155.lean](PrimorialRange151To155.lean) proves the
five equalities and

```lean
PrimorialRange.semiprime_151_155 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 155) :
  (OeisA38771.a n).IsSemiprime
```

This is a finite result; it proves neither the universal conjecture
nor either proposed limiting constant.

The 85 Lean sources contain one shared elliptic-curve primality verifier,
arithmetic/table tools, terminal Pocklington proofs, certificate chunks,
and the exact-value wrappers. Four common modules are byte-identical to
the 136–140 package, and three continuation modules are shared with the
141–145 package. The common extended table and terminal proofs support
the continuation through160, without later-index curve certificates here.

The minimum proof bounds all smaller possible offsets by products of two
primes at least $p_n$. Complete finite covers and kernel-checked base-2
Fermat failures exclude them. The reusable
[short-list cover lemma](PrimorialRangeFiniteCover.lean) checks eligible
prime lists and their products. Fermat exclusions are proved in groups
of at most eight and joined using
`List.all_append`, keeping kernel memory bounded. Curve inverse witnesses
are checked by the unchanged proved verifier. No numerical oracle is a
proof assumption; PARI/GP and Python are unnecessary for Lean replay.

The finite-cover, Fermat and table methods are adapted from
**@speech115's** [index-134 proof](https://github.com/speech115/open-math-agents/blob/7ad89ab7f7b72af0021bb3f57d44c296e5eb17c2/research/a038771-index134/A038771Index134.lean),
which credits **LostBee, PR #44922** for the table method. The factor/cube
arguments come from project reductions identified in the shared sources.
The [verifier](PrimorialRangeVerifier.lean) retains **Kim Morrison / Lean
FRO's Apache 2.0 copyright and attribution**, through the project's
[merged H4 source](https://github.com/lefttosolve2/open-math-agents/blob/23115df530ea23f09ac47dfa80f8e3ec263bb936/proofs/OeisA38771.conjecture2.R1.H1.R1.H4.lean).
This work was prepared for @marbin2050 with Codex assistance.

## Reproduction

Use Lean **4.33.1**, formal-conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and its pinned Mathlib.
From that checkout:

```sh
lake build FormalConjecturesUtil
mkdir -p .lake/build/lib/lean/FormalConjectures/OEIS
lake env lean -o .lake/build/lib/lean/FormalConjectures/OEIS/38771.olean \
  FormalConjectures/OEIS/38771.lean
```

The unchanged official file's open-conjecture warnings are expected.
Let `D` be this package's absolute path. Compile with warnings as errors,
in numeric certificate order. Memory limits are MiB; this recipe runs
only one compiler process at a time.

```sh
D=/absolute/path/to/this/directory
compile() {
  lake env sh -c '
    export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
    exec lean -R "$1" --memory="$3" -DwarningAsError=true \
      -o "$1/$2.olean" "$1/$2.lean"
  ' sh "$D" "$1" "$2"
}
compile PrimorialRangeTools 4096 || exit
compile PrimorialRangeVerifier 4096 || exit
compile PrimorialRangeTerminalPrimes 4096 || exit
compile PrimorialRangeArithmetic 6144 || exit
compile PrimorialRangeNextTable 6144 || exit
compile PrimorialRangeMoreTerminalPrimes 4096 || exit
compile PrimorialRangeFastReplay 4096 || exit
compile PrimorialRangeFiniteCover 4096 || exit
for n in 151 152 153 154 155
do
  for k in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15
  do
    M="PrimorialRangeIndex${n}Cert${k}"
    if [ -f "$D/$M.lean" ]; then compile "$M" 4096 || exit; fi
  done
  compile "PrimorialRangeIndex${n}" 4096 || exit
done
compile PrimorialRange151To155 4096 || exit
```

The `-R` option supports an external source directory, and `LEAN_PATH`
is set within Lake's environment to preserve Mathlib access. For the
original-predicate guard, put this in `D/Audit.lean` and run
`compile Audit 4096`:

```lean
import PrimorialRange151To155
/-! Original-predicate guard and dependency audit. -/
example (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 155) :
    type_of% (OeisA38771.conjecture2 n) :=
  PrimorialRange.semiprime_151_155 n hlo hhi
#print axioms PrimorialRange.semiprime_151_155
#print axioms PrimorialRange.exact_values_151_155
```

All final sources passed strict compilation using the frozen common core.
The combined theorem, original-predicate guard and eight dependency
audits passed; all reported only `propext`, `Classical.choice`, and
`Quot.sound`.
