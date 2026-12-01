# Five additional exact A038771 terms, checked in Lean

This directory is a standalone source package for indices **136 through
140**, using the registered definition `OeisA38771.a` from
[OEIS A038771](https://oeis.org/A038771). With zero-based primes
$p_0=2,p_1=3,\ldots$, it is the least composite $c>1$ for which
$Q_n+c$ is prime, where $Q_n=\prod_{i<n}p_i$.

| $n$ | Next prime $p_n$ | Exact $a(n)$ | Factorization |
|---:|---:|---:|---|
| 136 | 773 | 638257 | $787\cdot811$ |
| 137 | 787 | 698069 | $787\cdot887$ |
| 138 | 797 | 654481 | $809^2$ |
| 139 | 809 | 669043 | $809\cdot827$ |
| 140 | 811 | 670697 | $811\cdot827$ |

The entry module is
[PrimorialRange136To140.lean](PrimorialRange136To140.lean). It proves
the five equalities together, and

```lean
PrimorialRange.semiprime_136_140 (n : ℕ) (hlo : 136 ≤ n) (hhi : n ≤ 140) :
  (OeisA38771.a n).IsSemiprime
```

Semiprime means two prime factors **with multiplicity**, as the square
at index 138 illustrates. These are five new finite indices beyond the
earlier index-135 work. They do not prove the conjecture for every
index or either proposed limiting constant. No earlier-index result,
unmerged project module, numerical oracle, or open conjecture is used
as a proof assumption.

## Proof and source organization

Each accepted sum $Q_n+c$ has a kernel-replayed elliptic-curve primality
certificate. The shared
[verifier](PrimorialRangeVerifier.lean) checks curve membership,
nonsingularity and every scalar-addition inverse. Its point-count
bound and the terminal Pocklington certificates prove primality.
Index 137 uses a direct Pocklington closing certificate in place of
the last PARI elliptic step, whose size bound was weaker than the
inherited checker's bound. All proofs are checked by Lean.

The shared [arithmetic](PrimorialRangeArithmetic.lean) proves that a
composite admissible offset below $p_n^3$ is a product of two primes
at least $p_n$. One explicit prime-sum witness bounds the least offset.
For exactness, finite covers list every smaller possible prime product;
each smaller sum fails a base-2 Fermat congruence, computed by a binary
exponentiation program with a proved correctness theorem. A checked
prime-count table identifies the actual `Nat.nth Nat.Prime` values and
primorials in the catalog definition.

The 53 Lean files contain one shared verifier, one arithmetic module,
the six generic [table/fold tools](PrimorialRangeTools.lean), only the
56 [terminal-prime helpers](PrimorialRangeTerminalPrimes.lean) needed
by these five indices, certificate-data chunks, five exact-value
wrappers, and the entry module. Small chunks keep kernel-replay memory
bounded. No later-index certificates, generated binaries, logs, or
development scripts are included. PARI and Python are not needed to
replay this package.

## Attribution

This work was prepared for @marbin2050 with Codex assistance. It adapts
**@speech115's**
[pinned exact index-134 proof](https://github.com/speech115/open-math-agents/blob/7ad89ab7f7b72af0021bb3f57d44c296e5eb17c2/research/a038771-index134/A038771Index134.lean),
including its finite-cover and Fermat argument. The six table/fold
tools retain their proof bodies under a new namespace, without the
earlier numerical tables or results. The table method is credited
there to **LostBee, PR #44922**. The cube/factor arguments originate
in the project's reductions `OeisA38771.conjecture2.R1.H1.R1` and
`OeisA38771.conjecture1.R1.H2.R1`.

The shared curve checker comes through the project's
[merged H4 source](https://github.com/lefttosolve2/open-math-agents/blob/23115df530ea23f09ac47dfa80f8e3ec263bb936/proofs/OeisA38771.conjecture2.R1.H1.R1.H4.lean).
Its source retains **Kim Morrison / Lean FRO's Apache 2.0 copyright
and attribution**, and identifies HexECPP and HexECPPTheory at
commit `3a1b9813b1d1876ae0c89f5cfc20da05547bd854` of
[kim-em/hex-dev](https://github.com/kim-em/hex-dev/tree/3a1b9813b1d1876ae0c89f5cfc20da05547bd854).
The verifier body is reused with narrowed Mathlib imports and distinct
namespaces; no new primality criterion is claimed.

## Reproduction

Use Lean **4.33.1** and formal-conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with its pinned Mathlib.
From that checkout, build the unchanged catalog module:

```sh
lake build FormalConjecturesUtil
mkdir -p .lake/build/lib/lean/FormalConjectures/OEIS
lake env lean -o .lake/build/lib/lean/FormalConjectures/OEIS/38771.olean \
  FormalConjectures/OEIS/38771.lean
```

Its original open-conjecture warnings are expected. Let `D` be this
directory's absolute path. Compile all new sources with warnings as
errors; memory limits below are in MiB. The larger one-time arithmetic
check runs alone, and this loop uses one compiler process at a time.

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
for n in 136 137 138 139 140
do
  for k in 0 1 2 3 4 5 6 7 8 9 10
  do
    M="PrimorialRangeIndex${n}Cert${k}"
    if [ -f "$D/$M.lean" ]; then compile "$M" 4096 || exit; fi
  done
  compile "PrimorialRangeIndex${n}" 4096 || exit
done
compile PrimorialRange136To140 4096 || exit
```

The certificate parts must be compiled in numeric order, including
part 10 after part 9. `-R` permits sources outside the formal-conjectures
checkout; setting `LEAN_PATH` inside Lake preserves Mathlib access.

For the original-predicate guard and an axiom audit, put this in a
temporary `Audit.lean` in `D` and run `compile Audit 4096`:

```lean
import PrimorialRange136To140
/-! Original-predicate guard and axiom checks. -/
example (n : ℕ) (hlo : 136 ≤ n) (hhi : n ≤ 140) :
    type_of% (OeisA38771.conjecture2 n) :=
  PrimorialRange.semiprime_136_140 n hlo hhi
#print axioms PrimorialRange.semiprime_136_140
#print axioms PrimorialRange.exact_values_136_140
```

All 53 source modules passed a fresh-cache replay with warnings as
errors. The original-predicate guard and all ten axiom audits also
passed, using only `propext`, `Classical.choice`, and `Quot.sound`.
