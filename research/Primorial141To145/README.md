# Five further exact A038771 terms

This package proves the exact registered values and semiprimality at
indices **141 through 145**:

| $n$ | Next prime $p_n$ | Exact $a(n)$ | Factorization |
|---:|---:|---:|---|
| 141 | 821 | 693853 | $827\cdot839$ |
| 142 | 823 | 744193 | $839\cdot887$ |
| 143 | 827 | 727609 | $853^2$ |
| 144 | 829 | 741317 | $859\cdot863$ |
| 145 | 839 | 727609 | $853^2$ |

Here $p_0=2,p_1=3,\ldots$, $Q_n=\prod_{i<n}p_i$, and $a(n)$ is the least
composite integer $c>1$ for which $Q_n+c$ is prime. The entry source
[PrimorialRange141To145.lean](PrimorialRange141To145.lean) proves both
the five equalities and

```lean
PrimorialRange.semiprime_141_145 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 145) :
  (OeisA38771.a n).IsSemiprime
```

This uses the actual `OeisA38771.a` from the official catalog module.
It is a finite result, without an assertion for every index or a limiting
constant. Semiprime counts prime factors with multiplicity.

## Checked method and provenance

The 69 Lean sources contain one shared elliptic-curve primality verifier,
arithmetic/table tools, terminal Pocklington certificates, bounded-memory
certificate chunks, and five exact-value wrappers. Four common modules
are byte-identical to those in the 136–140 package. The extended prime
table and additional terminal-prime module support the continuation
through index160; no later-index curve certificates are included here.

Each accepted $Q_n+c$ has a kernel-replayed primality certificate. The
[inverse-witness adapter](PrimorialRangeFastReplay.lean) supplies explicit
inverse literals to the unchanged proved checker. The checker verifies
the discriminant inverse and every inverse used in scalar multiplication;
no new primality criterion or trusted computation is introduced.

The [shared arithmetic](PrimorialRangeArithmetic.lean) bounds the minimum
by an explicit admissible witness below $p_n^3$. Every smaller possible
composite offset is then a product of two primes at least $p_n$. Finite
covers enumerate those products, and proved binary exponentiation checks
a base-2 Fermat failure for each smaller candidate. A kernel-checked count
table identifies the actual catalog primes and primorials.

The finite-cover, Fermat and table methods are adapted from
**@speech115's** [index-134 proof](https://github.com/speech115/open-math-agents/blob/7ad89ab7f7b72af0021bb3f57d44c296e5eb17c2/research/a038771-index134/A038771Index134.lean),
which credits **LostBee, PR #44922** for the table method. The factor/cube
arguments come from project reductions identified in the shared sources.
The [curve verifier](PrimorialRangeVerifier.lean) retains **Kim Morrison /
Lean FRO's Apache 2.0 copyright and attribution**, through the project's
[merged H4 proof](https://github.com/lefttosolve2/open-math-agents/blob/23115df530ea23f09ac47dfa80f8e3ec263bb936/proofs/OeisA38771.conjecture2.R1.H1.R1.H4.lean).
This work was prepared for @marbin2050 with Codex assistance. Certificate
discovery used PARI/GP and Python; neither is needed for Lean replay.

## Reproduction

Use Lean **4.33.1**, formal-conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and its pinned Mathlib. From
that checkout, build the unchanged catalog module:

```sh
lake build FormalConjecturesUtil
mkdir -p .lake/build/lib/lean/FormalConjectures/OEIS
lake env lean -o .lake/build/lib/lean/FormalConjectures/OEIS/38771.olean \
  FormalConjectures/OEIS/38771.lean
```

Its original open-conjecture warnings are expected. Set `D` to this
directory's absolute path. These commands compile new sources with
warnings as errors and one compiler process at a time; limits are MiB.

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
for n in 141 142 143 144 145
do
  for k in 0 1 2 3 4 5 6 7 8 9 10 11
  do
    M="PrimorialRangeIndex${n}Cert${k}"
    if [ -f "$D/$M.lean" ]; then compile "$M" 4096 || exit; fi
  done
  compile "PrimorialRangeIndex${n}" 4096 || exit
done
compile PrimorialRange141To145 4096 || exit
```

Compile certificate parts in numeric order. The `-R` option permits
sources outside the project checkout, and `LEAN_PATH` is set inside
Lake's environment to preserve Mathlib access.

For the original-predicate guard and an audit, save this as `Audit.lean`
in `D`, then run `compile Audit 4096`:

```lean
import PrimorialRange141To145
/-! Original-predicate guard and axiom checks. -/
example (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 145) :
    type_of% (OeisA38771.conjecture2 n) :=
  PrimorialRange.semiprime_141_145 n hlo hhi
#print axioms PrimorialRange.semiprime_141_145
#print axioms PrimorialRange.exact_values_141_145
```

All 69 sources passed strict compilation using the frozen common core.
The original-predicate guard and eight dependency audits passed; all
reported only `propext`, `Classical.choice`, and `Quot.sound`.
