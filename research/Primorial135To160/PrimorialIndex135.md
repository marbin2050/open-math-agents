# A038771: the exact term at index 135, checked in Lean

For [OEIS A038771](https://oeis.org/A038771), the catalog definition is

$$Q_n=\prod_{i=0}^{n-1}p_i,\qquad
a(n)=\min\{c>1:c\text{ composite and }Q_n+c\text{ prime}\},$$

where $p_0=2,p_1=3,\ldots$. The new finite results here are

$$a(135)=693347=787\cdot881,$$

$$a(135)\text{ has exactly two prime factors, counted with multiplicity}.$$

At this index $Q_{135}$ is the product of the first 135 primes, ending
at 761, and the next prime is 769. These are statements about the
actual registered `OeisA38771.a`, not an independently defined
numerical sequence. The exact equality is
`PrimorialIndex135.exact_value_135`; the independent semiprimality
proof is `PrimorialIndex135.semiprime_135`.

This is one additional finite index. It does not settle the conjecture
that every term is semiprime, or either conjectured limiting constant.
It also does not by itself prove a theorem covering every index up to
135: the earlier finite results are separate prior proofs.

## The certificate and the upper-bound argument

The number $Q_{135}+693347$ has 319 decimal digits. PARI generated a
50-step elliptic-curve primality certificate for it. The Lean sources
replay those steps and a terminal Pocklington certificate in the
kernel; they do not assume the output of a probable-prime test or
trust PARI as an oracle. In particular,

```lean
PrimorialIndex135.prime_sum_135 :
  ((∏ j ∈ Finset.range 135, Nat.nth Nat.Prime j) + 693347).Prime
```

Since $693347$ is composite and
$693347<769^3=454756609$, it gives an upper bound for the actual
least offset. Every prime factor of an admissible positive offset
must be at least 769: a smaller prime would divide $Q_{135}$ and
the offset, hence the strictly larger prime sum. Any composite with
three or more prime factors of size at least 769 is at least
$769^3$. Thus the least offset is semiprime. This proof needs no
minimality computation for the chosen witness.

## Exact minimality

For the stronger equality, suppose the least offset were less than
693347. The same cube argument expresses it as a product of two
primes at least 769. Both primes must be at most 901. There are exactly
91 distinct prime products in this range below 693347.

The [exact-value companion](PrimorialIndex135Exact.lean) checks a
finite cover indexed by `Fin 133 × Fin 133`, representing the integers
769 through 901. For each of the 91 products $c$, a base-2 Fermat
congruence fails for $Q_{135}+c$. Its modular-exponentiation checker
has a proved equality with ordinary natural-number exponentiation.
These are compositeness certificates only; the primality of the
accepted sum comes from the elliptic-curve certificate. The finite
cover, all 91 modular computations, and the final minimum argument
are checked by Lean.

## Prior work and source provenance

The OEIS entry credits Dmitry Kamenetsky's finite evidence, dated
January 6, 2019. The project already had proofs through index 133.
**@speech115** then proved the exact value and semiprimality at index
134 in
[this pinned source](https://github.com/speech115/open-math-agents/blob/7ad89ab7f7b72af0021bb3f57d44c296e5eb17c2/research/a038771-index134/A038771Index134.lean).
The present code adapts that proof's cube-bound, prime-count table,
and exact-minimum methods to index 135, with new certificate data.
The work was prepared for @marbin2050 with Codex assistance.

The inherited elliptic-curve checker comes through the project's
[merged H4 implementation](https://github.com/lefttosolve2/open-math-agents/blob/23115df530ea23f09ac47dfa80f8e3ec263bb936/proofs/OeisA38771.conjecture2.R1.H1.R1.H4.lean).
Its source retains **Kim Morrison / Lean FRO's Apache 2.0 copyright
and attribution**, and identifies the original HexECPP and
HexECPPTheory code at commit
`3a1b9813b1d1876ae0c89f5cfc20da05547bd854` of
[kim-em/hex-dev](https://github.com/kim-em/hex-dev/tree/3a1b9813b1d1876ae0c89f5cfc20da05547bd854).
The prime-count-table method is credited there to **LostBee,
PR #44922**. The generic cube-bound lemmas originate in the project
reduction `OeisA38771.conjecture2.R1.H1.R1`; the three factor lemmas
in the exact companion come from
`OeisA38771.conjecture1.R1.H2.R1`.
The inherited checker was adjusted from `letI` to `let` at six local
bindings to satisfy the pinned version's style checks. No new
primality-verification principle is claimed.

## Sources and reproduction

The nine Lean sources are:

* [PrimorialIndex135Verifier.lean](PrimorialIndex135Verifier.lean):
  inherited elliptic-curve and Pocklington verification theory;
* [PrimorialIndex135Arithmetic.lean](PrimorialIndex135Arithmetic.lean):
  generic cube criterion and checked prime-index table;
* [certificate 0](PrimorialIndex135Certificate0.lean),
  [certificate 1](PrimorialIndex135Certificate1.lean),
  [certificate 2](PrimorialIndex135Certificate2.lean),
  [certificate 3](PrimorialIndex135Certificate3.lean),
  [certificate 4](PrimorialIndex135Certificate4.lean):
  terminal Pocklington proof and 50 elliptic-curve steps;
* [PrimorialIndex135.lean](PrimorialIndex135.lean):
  prime-sum theorem, least-offset upper bound, and semiprimality;
* [PrimorialIndex135Exact.lean](PrimorialIndex135Exact.lean):
  the 91 exclusions and exact minimum.

They were checked with Lean **4.33.1**, formal-conjectures commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and its pinned Mathlib.
From that formal-conjectures checkout, let `D` be the absolute directory
containing the nine files. Build the unchanged official definition:

```sh
lake build FormalConjecturesUtil
mkdir -p .lake/build/lib/lean/FormalConjectures/OEIS
lake env lean -o .lake/build/lib/lean/FormalConjectures/OEIS/38771.olean \
  FormalConjectures/OEIS/38771.lean
```

The official file contains its original open conjectures, so warnings
for those declarations are expected. Compile all new modules with
warnings treated as errors:

```sh
D=/absolute/path/to/the/source/directory
for M in PrimorialIndex135Verifier PrimorialIndex135Arithmetic \
  PrimorialIndex135Certificate0 PrimorialIndex135Certificate1 \
  PrimorialIndex135Certificate2 PrimorialIndex135Certificate3 \
  PrimorialIndex135Certificate4 PrimorialIndex135 PrimorialIndex135Exact
do
  lake env sh -c '
    export LEAN_PATH="${LEAN_PATH:+$LEAN_PATH:}$1"
    exec lean -R "$1" -DwarningAsError=true \
      -o "$1/$2.olean" "$1/$2.lean"
  ' sh "$D" "$M" || exit
done
```

`-R` makes the external source directory Lean's input root; adding the
directory inside Lake's environment preserves its Mathlib dependencies.
PARI is not required for this kernel replay. All new modules compiled
with exit 0. The final ten elliptic-curve steps took 65.059 seconds,
the semiprime wrapper 21.656 seconds, and the exact-value companion
43.282 seconds in the recorded local run; these are timings, not
portable performance guarantees.

A separate strict audit checked the registered-type guard
`type_of% (OeisA38771.conjecture2 135)` and the exact-value type, and
exited 0. The seven audited declarations (both final results, the
prime sum, the upper bound, the generic witness criterion, and the
two primality-verification soundness theorems) depend only on
`propext`, `Classical.choice`, and `Quot.sound`. In particular they
do not use either open catalog conjecture as a proof assumption.
