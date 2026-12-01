# A354516: an explicit integer with exactly five solutions

Contributed by GitHub account **marbin2050**, with assistance from Codex.

Let $\operatorname{gpf}$ be the greatest prime factor. The integer

$$\boxed{K=4624952730176985163=1181\cdot1997\cdot8389\cdot11483\cdot20357}$$

has **exactly five** solutions of
$m-\operatorname{gpf}(m)=K$, $m\ge2$.
Consequently the first-occurrence term $a(5)$ of
[OEIS A354516](https://oeis.org/A354516) **exists**, and, combining this
witness with the [separate exhaustive trillion-bound certificate](GreatestFactorFive.md),

$$10^{12}<a(5)\le4624952730176985163.$$

This gives an explicit upper bound, **not the exact minimum**. It also
shows that [A354512](https://oeis.org/A354512) attains 5, without settling
its unboundedness question. Neither sequence's unrestricted conjectures
are claimed solved.

## Direct certificate

The five factors of $K$ are distinct primes. For each such prime $p$,
the following is a complete factorization of $K/p+1$:

| $p$ | $K/p+1$ | Factorization |
|---:|---:|:---|
|1181|3916132709718024|$2^3\cdot3^2\cdot17\cdot19\cdot47^2\cdot109\cdot761\cdot919$|
|1997|2315950290524280|$2^3\cdot3\cdot5\cdot17\cdot23\cdot31\cdot43\cdot101\cdot523\cdot701$|
|8389|551311566357968|$2^4\cdot13\cdot17\cdot4567\cdot5081\cdot6719$|
|11483|402765194650962|$2\cdot3\cdot11^2\cdot13\cdot17\cdot31\cdot67\cdot601\cdot2011$|
|20357|227192254761360|$2^4\cdot3\cdot5\cdot7\cdot17\cdot47\cdot11027\cdot15349$|

Every prime appearing in a row is at most its row's $p$. Thus
$K+p=p(K/p+1)$ has greatest prime factor exactly $p$, giving the five
distinct solutions

$$\begin{aligned}
m_1&=4624952730176986344,\\
m_2&=4624952730176987160,\\
m_3&=4624952730176993552,\\
m_4&=4624952730176996646,\\
m_5&=4624952730177005520.
\end{aligned}$$

There are no others: if $m-\operatorname{gpf}(m)=K>0$, then
$p=\operatorname{gpf}(m)$ is prime, $p\mid m$, and therefore $p\mid K$.
Also $m=K+p$. The complete factorization of $K$ leaves exactly the five
listed possibilities, each of which was checked. This proves the exact
count, not merely a lower bound of five solutions.

## Independent reproduction

Run the small standard-library Python checker:

```console
python GreatestFactorFiveWitness.py
```

It computes the complete factorization of $K$ and of **each $K+p$ directly
by ordinary trial division**, without using supplied factors to guide the
algorithm. It also independently factors all five quotients in the table
and verifies the decimal product and distinctness. These factorizations
prove primality of the displayed factors; no probabilistic primality
test, external factorization table, or large search is needed to verify
the witness. Explicit exceptions enforce the checks even under
`python -O`.

## Discovery, attribution and scope

Jianing Song introduced the sequences and the prime-divisor formulation
in 2022; see the primary records
[A354516](https://github.com/oeis/oeisdata/blob/main/seq/A354/A354516.seq)
and [A354512](https://github.com/oeis/oeisdata/blob/main/seq/A354/A354512.seq).
The merged project R1 reduction by **@dogaozden** uses that known
formulation. This work does not claim that formulation as new.

The witness was found in a separate directed search among five distinct
primes all congruent to 8 modulo 17. Since $8^4\equiv-1\pmod{17}$,
every four-prime complementary product plus one is divisible by 17,
which helps its smoothness. The search precomputed greatest prime factors
of four-prime complements using exact gcds with a primorial, then tested
the five complementary conditions. Its selected pool contained 145
primes from 1181 through 21751. It completed with exit code 0 and found
this witness in 121.367 seconds. This was a structured search, not an
exhaustive search over all $k$ below $K$; it supplies no minimality claim.

The small checker above is independent of that search's primorial,
multiword arithmetic, lookup table, and graph enumeration. The witness
and the frozen trillion-bound computation are separate certificates.
No priority claim or external peer-review claim is made.

## Registered Lean verification

[GreatestFactorFiveWitness.lean](GreatestFactorFiveWitness.lean) now proves,
using the actual registered definitions, the following unconditional results
in namespace `OMA.GreatestFactorFiveWitness`:

* `numSol_five`: `numSol 4624952730176985163 = 5`.
* `exists_five`: there is a natural number with exactly five solutions.
* `fifth_has_five`: `numSol (a 5) = 5`.
* `fifth_pos_and_le`: `0 < a 5 ∧ a 5 ≤ 4624952730176985163`.

There is **no `NoMinusOne` assumption** about the other sequence terms.
The proof imports the independently checked counting identity
[GreatestPrimeFactorCount.lean](GreatestPrimeFactorCount.lean). It proves
the factorization of $K$ and all five greatest-prime-factor computations
from lists of small primes, rather than evaluating factorization on a
giant numeral. The source passed strict checking with exit code 0.
A separate audit of twelve public results and four exact type guards
also returned exit code 0 in 19.304 seconds. Every result depends only
on `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
The separate lower bound $a(5)>10^{12}$ remains an exact computational
certificate; that exhaustive search has not been formalized in Lean.

For reproduction use Lean 4.33.1 and Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.
Let `D` be an absolute directory containing the two research Lean files.
Place unmodified copies of the project's official
`statements/oeis-a354516.lean` and `reductions/oeis-a354516.R1.lean` at
`D/OMAStatements/S_oeis_a354516.lean` and
`D/OMAReductions/R_oeis_a354516_R1.lean`, respectively.
From the pinned Mathlib environment run:

```sh
D=/absolute/path/to/research
lean_local () {
  lake env sh -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; source_root=$1; shift; exec lean -R "$source_root" "$@"' _ "$D" "$@"
}
lean_local -o "$D/OMAStatements/S_oeis_a354516.olean" "$D/OMAStatements/S_oeis_a354516.lean"
lean_local -DwarningAsError=true -o "$D/OMAReductions/R_oeis_a354516_R1.olean" "$D/OMAReductions/R_oeis_a354516_R1.lean"
lean_local -DwarningAsError=true -o "$D/GreatestPrimeFactorCount.olean" "$D/GreatestPrimeFactorCount.lean"
lean_local -DwarningAsError=true -o "$D/GreatestFactorFiveWitness.olean" "$D/GreatestFactorFiveWitness.lean"
```

The catalog statement's admitted general conjecture produces its usual
warning in the first command. The new results do not depend on that
admitted theorem, as the axiom audit verifies. To reproduce the four
core checks, save the following as `D/WitnessAudit.lean` and run
`lean_local -DwarningAsError=true "$D/WitnessAudit.lean"`:

```lean
import GreatestFactorFiveWitness

example : OMA.S_oeis_a354516.numSol 4624952730176985163 = (5 : ℕ∞) :=
  OMA.GreatestFactorFiveWitness.numSol_five

#print axioms OMA.GreatestFactorFiveWitness.numSol_five
#print axioms OMA.GreatestFactorFiveWitness.exists_five
#print axioms OMA.GreatestFactorFiveWitness.fifth_has_five
#print axioms OMA.GreatestFactorFiveWitness.fifth_pos_and_le
```
