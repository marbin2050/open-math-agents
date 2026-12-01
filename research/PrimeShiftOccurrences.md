# Every positive least index occurs arbitrarily far out in A231725

Contributed by GitHub account **marbin2050**, with assistance from Codex.

For every positive integer $k$ and every bound $B$, there is an integer
$n>B$ such that

$$k<n,\qquad n+k+2^k\text{ is prime},$$

$$n+j+2^j\text{ is not prime for every }1\le j<k.$$

Thus every positive integer occurs as the exact least successful index
for arbitrarily large inputs in [OEIS A231725](https://oeis.org/A231725).
The theorem is unconditional and kernel-checked in
[PrimeShiftOccurrences.lean](PrimeShiftOccurrences.lean), using
`import Mathlib` only. It introduces no least-index function and uses
the explicit inequalities and prime predicate of the public problem.

The underlying prime-existence conjecture is the second assertion of
Zhi-Wei Sun's [Conjecture 1.3(i), *On $a^n+bn$ modulo $m$](https://arxiv.org/abs/1312.1166).
The congruence construction and Dirichlet's theorem are classical tools;
no priority claim is made. The open assertion that **every** $n>3$
admits some successful $0<k<n$, including the project's large-input
step `oeis-a231725.R1.H2`, remains unresolved here.

## Proof

Put $d_j=j+2^j$ and fix $k\ge1$. For $1\le j<k$,

$$d_k-d_j\ge3,$$

because $d_{j+1}-d_j=1+2^j\ge3$ and the sequence $d_j$ is increasing.
Let $D=d_k$ and $M=D!$. By Dirichlet's theorem, choose a prime

$$p\equiv1\pmod M,\qquad p>B+k+2D.$$

Set $n=p-D$. Then $n>B$, $k<n$, $n>D$, and
$n+k+2^k=p$ is prime.
For each $1\le j<k$, define

$$m_j=D-d_j-1.$$

The gap inequality gives $2\le m_j\le D$, so $m_j\mid M$ and hence
$m_j\mid p-1$. But

$$n+j+2^j=p-D+d_j=(p-1)-m_j.$$

Therefore $m_j$ divides this earlier term. The term exceeds $n>D\ge m_j$,
so $m_j$ is a proper divisor greater than one, proving compositeness.
For $k=1$ the earlier-index condition is empty and the same construction
applies. This proves the theorem for every positive $k$.

The proof uses Mathlib's fully proved Dirichlet theorem
`Nat.forall_exists_prime_gt_and_modEq`, in
[PrimesInAP.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/LSeries/PrimesInAP.lean).
No admitted catalog statement or unproved prime-distribution hypothesis
is imported.

## Further checked forms

The three public theorems are in namespace `PrimeShiftOccurrences`:

* `arbitrarily_large_first_index` is the explicit theorem above.
* `arbitrarily_large_first_index_tail` additionally requires $3<n$ and
  $73<n$, matching the large-input inequalities of the active problem.
* `arbitrarily_large_first_above` takes any ceiling $K$ and constructs
  arbitrarily large $n$ whose first successful index is exactly $K+1$.
  In particular every index $1\le j\le K$ fails, while $K+1<n$ succeeds.

The last result shows that no fixed finite ceiling on the index search
can cover all large inputs, even within these guaranteed successful
inputs. These are cofinal occurrence statements; no density or bound
for the first occurrence of a specified $k$ is claimed.

## Exact kernel guards and reproduction

Use Lean 4.33.1 with Mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`.
Let `D` be the absolute directory containing the source. From the pinned
Mathlib environment, compile it with strict warnings:

```sh
D=/absolute/path/to/research
lake env lean -R "$D" -DwarningAsError=true -o "$D/PrimeShiftOccurrences.olean" "$D/PrimeShiftOccurrences.lean"
```

Save the following as `D/AuditPrimeShift.lean`:

```lean
import PrimeShiftOccurrences

example : ∀ k : ℕ, 0 < k → ∀ B : ℕ,
    ∃ n : ℕ, B < n ∧ k < n ∧ (n + k + 2 ^ k).Prime ∧
      ∀ j : ℕ, 0 < j → j < k → ¬ (n + j + 2 ^ j).Prime :=
  PrimeShiftOccurrences.arbitrarily_large_first_index

example : ∀ k : ℕ, 0 < k → ∀ B : ℕ,
    ∃ n : ℕ, B < n ∧ 3 < n ∧ 73 < n ∧ k < n ∧
      (n + k + 2 ^ k).Prime ∧
      ∀ j : ℕ, 0 < j → j < k → ¬ (n + j + 2 ^ j).Prime :=
  PrimeShiftOccurrences.arbitrarily_large_first_index_tail

example : ∀ K B : ℕ, ∃ n : ℕ, B < n ∧ K + 1 < n ∧
    (n + (K + 1) + 2 ^ (K + 1)).Prime ∧
      ∀ j : ℕ, 0 < j → j ≤ K → ¬ (n + j + 2 ^ j).Prime :=
  PrimeShiftOccurrences.arbitrarily_large_first_above

#print axioms PrimeShiftOccurrences.arbitrarily_large_first_index
#print axioms PrimeShiftOccurrences.arbitrarily_large_first_index_tail
#print axioms PrimeShiftOccurrences.arbitrarily_large_first_above
```

Run the separate guards with the local module on the search path:

```sh
lake env sh -c 'export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"; exec lean -R "$1" -DwarningAsError=true "$1/AuditPrimeShift.lean"' _ "$D"
```

The strict source check returned exit code **0** in 29.517 seconds.
The separate three exact-type guards and axiom audit returned exit code
**0** in 27.446 seconds. All three public results depend only on
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.
The proof uses neither `sorry`, new axioms, nor `native_decide`.

The checked source has SHA-256
`6274629c9aba7c30652dbcdae4dd87091648d59c305628ba4e5ba0c34d21cddd`.
This verifies the stated partial theorem; it is not a universal proof
or a refutation of Sun's conjecture, and no external peer-review claim
is made.
