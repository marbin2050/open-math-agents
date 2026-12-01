# Exact A038771 values 135 through 160

This source package proves the exact registered values and semiprimality
at every index **135 through 160**. The previously frozen index 135 proof
is included unchanged; the added Lean-checked range is **136 through 160**.
The universal conjecture and the proposed limiting constants remain open.

For zero-based primes $p_0=2,p_1=3,\ldots$, let
$Q_n=\prod_{i<n}p_i$. The official function `OeisA38771.a n` is the least
composite integer $c>1$ such that $Q_n+c$ is prime. The entry source
[PrimorialRange135To160.lean](PrimorialRange135To160.lean) proves

```lean
PrimorialRange.semiprime_135_160 (n : ℕ) (hlo : 135 ≤ n) (hhi : n ≤ 160) :
  (OeisA38771.a n).IsSemiprime
```

`PrimorialRange.exact_values_135_160` identifies each value with the
corresponding entry of the explicit 26-element list in that source.
The separate [136–160 interface](PrimorialRange136To160.lean) also
packages just the 25 added indices. Semiprime counts factors with
multiplicity, including the squares below.

| $n$ | Exact $a(n)$ | Factorization |
|---:|---:|---|
| 135 | 693347 | $787\cdot881$ |
| 136 | 638257 | $787\cdot811$ |
| 137 | 698069 | $787\cdot887$ |
| 138 | 654481 | $809^2$ |
| 139 | 669043 | $809\cdot827$ |
| 140 | 670697 | $811\cdot827$ |
| 141 | 693853 | $827\cdot839$ |
| 142 | 744193 | $839\cdot887$ |
| 143 | 727609 | $853^2$ |
| 144 | 741317 | $859\cdot863$ |
| 145 | 727609 | $853^2$ |
| 146 | 824851 | $853\cdot967$ |
| 147 | 804413 | $883\cdot911$ |
| 148 | 815153 | $887\cdot919$ |
| 149 | 783221 | $883\cdot887$ |
| 150 | 835781 | $877\cdot953$ |
| 151 | 898343 | $929\cdot967$ |
| 152 | 891127 | $941\cdot947$ |
| 153 | 822649 | $907^2$ |
| 154 | 870473 | $929\cdot937$ |
| 155 | 930131 | $911\cdot1021$ |
| 156 | 877969 | $937^2$ |
| 157 | 948509 | $929\cdot1021$ |
| 158 | 936799 | $953\cdot983$ |
| 159 | 1033133 | $983\cdot1051$ |
| 160 | 1060459 | $1009\cdot1051$ |

## Method and source scope

The 365 proof modules form the entry source's closed dependency graph.
The additional audit script reproduces the type guards and axiom checks. They contain the nine unchanged index 135 sources, one common
verifier for all 25 added indices, shared arithmetic and count tables,
terminal Pocklington proofs, certificate data and finite minimum proofs.
No binaries, logs, discovery scripts or numerical oracle are required.
The earlier frozen source packets are preserved byte for byte.

Each accepted $Q_n+c$ has a kernel-replayed elliptic-curve primality
certificate. The proved cube/factor bound reduces every smaller possible
composite offset to a product of two primes at least $p_n$. Complete
finite covers and proved base-2 Fermat failures exclude those products.
The tables are checked against `Nat.count Nat.Prime` and `Nat.nth`.

The [explicit-inverse adapter](PrimorialRangeFastReplay.lean) uses the
unchanged proved curve checker. Its supplied inverse literals are checked.
The [short-list cover lemma](PrimorialRangeFiniteCover.lean) reduces large
rectangular checks to eligible prime lists and their products. Fermat
failures are proved in groups of at most eight; indices 159 and 160 separate
their data and groups into modules checking at most 32 exclusions each.
These are memory-management choices, without additional assumptions.

The finite-cover, Fermat and table methods are adapted from
**@speech115's** [index-134 proof](https://github.com/speech115/open-math-agents/blob/7ad89ab7f7b72af0021bb3f57d44c296e5eb17c2/research/a038771-index134/A038771Index134.lean),
which credits **LostBee, PR #44922** for the table method. The factor/cube
arguments originate in the project reductions identified in the sources.
The [shared verifier](PrimorialRangeVerifier.lean) retains **Kim Morrison /
Lean FRO's Apache 2.0 copyright and attribution**, through the project's
[merged H4 source](https://github.com/lefttosolve2/open-math-agents/blob/23115df530ea23f09ac47dfa80f8e3ec263bb936/proofs/OeisA38771.conjecture2.R1.H1.R1.H4.lean).
The Apache 2.0 license text for the reused verifiers is included in
[LICENSE](LICENSE), copied unchanged from the pinned Mathlib `LICENSE`.
The [unchanged index 135 note](PrimorialIndex135.md) records its original
proof and provenance. This work was prepared for @marbin2050 with Codex
assistance. Certificate discovery used PARI/GP and Python; neither is
needed to replay the Lean source package.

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

The official file's original open-conjecture warnings are expected.
Set `D` to this package's absolute path. First compile the nine frozen
index 135 sources with their original recipe:

```sh
D=/absolute/path/to/this/directory
for M in PrimorialIndex135Verifier PrimorialIndex135Arithmetic \
  PrimorialIndex135Certificate0 PrimorialIndex135Certificate1 \
  PrimorialIndex135Certificate2 PrimorialIndex135Certificate3 \
  PrimorialIndex135Certificate4 PrimorialIndex135 PrimorialIndex135Exact
do
  lake env sh -c '
    export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
    exec lean -R "$1" -DwarningAsError=true \
      -o "$1/$2.olean" "$1/$2.lean"
  ' sh "$D" "$M" || exit
done
```

Then compile the added range. The limits below are MiB. This recipe runs
one compiler process at a time; the new table checks have a 6144 MiB cap,
and all other new modules have a 4096 MiB cap.

```sh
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
for n in 136 137 138 139 140 141 142 143 144 145 146 147 148 149 150 151 152 153 154 155 156 157 158 159 160
do
  for k in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15
  do
    M="PrimorialRangeIndex${n}Cert${k}"
    if [ -f "$D/$M.lean" ]; then compile "$M" 4096 || exit; fi
  done
  if [ -f "$D/PrimorialRangeIndex${n}Data.lean" ]; then
    compile "PrimorialRangeIndex${n}Data" 4096 || exit
    for k in 0 1 2 3 4 5
    do
      M="PrimorialRangeIndex${n}Fermat${k}"
      if [ -f "$D/$M.lean" ]; then compile "$M" 4096 || exit; fi
    done
  fi
  compile "PrimorialRangeIndex${n}" 4096 || exit
done
for lo in 136 141 146 151 156
do
  hi=$((lo+4))
  compile "PrimorialRange${lo}To${hi}" 4096 || exit
done
compile PrimorialRange136To160 4096 || exit
compile PrimorialRange135To160 4096 || exit
```

Certificate parts must be compiled in numeric order. The `-R` option
supports sources outside the project checkout, and setting `LEAN_PATH`
inside Lake preserves Mathlib access. 
The included [Audit135To160.lean](Audit135To160.lean) checks both original
predicate guards and eight axiom sets. Run:

```sh
compile Audit135To160 4096 || exit
```

[Audit135To160-output.txt](Audit135To160-output.txt) is the recorded final
audit output, including the compiler driver's exit status. The combined
135–160 module compiled with exit 0, followed by the audit with exit 0.
Every reported axiom set is a subset of `propext`, `Classical.choice`,
and `Quot.sound`; the short-list cover lemma uses only `propext`.

All 356 added-range modules were compiled with warnings as errors. The
nine index 135 sources preserve their previously verified state unchanged.
The new per-index checks passed at 4096 MiB; only the two shared table
checks used 6144 MiB. `MANIFEST.json` records every shipped payload's SHA256.
