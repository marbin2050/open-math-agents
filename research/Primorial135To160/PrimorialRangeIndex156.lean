import PrimorialRangeFiniteCover
import PrimorialRangeNextTable
import PrimorialRangeIndex156Cert13

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index156

private abbrev Q : ℕ := 32365034185618020010716991513958659767082943236694935729328906136551863378072625698564549664662002553551382345074856987881103473255815956621387223447804841155658305239172609952384690477550897152816216908432126258545416331558137240581301042339607841611309055744941010472200207903859708352679007908322424571268778054926384062108162417863979176373973320401208882140740392521915282470

private def candidates : List ℕ := [844561, 853751, 861103, 863041, 864779, 870293, 870473, 874189, 875807]

private def eligiblePrimes : List ℕ := [919, 929, 937, 941, 947, 953]

private theorem prime_mem : ∀ i : Fin 37,
    PrimorialRange.Tools.isPrimeB (919+i.val) = true →
    919+i.val ∈ eligiblePrimes := by decide +kernel

private theorem small_cover : ∀ i j : Fin eligiblePrimes.length,
    eligiblePrimes.get i * eligiblePrimes.get j < 877969 →
    eligiblePrimes.get i * eligiblePrimes.get j ∈ candidates := by decide +kernel

private theorem cover : ∀ i j : Fin 37,
    (PrimorialRange.Tools.isPrimeB (919+i.val) &&
      PrimorialRange.Tools.isPrimeB (919+j.val) &&
      ((919+i.val)*(919+j.val) < 877969)) →
    (919+i.val)*(919+j.val) ∈ candidates :=
  cover_by_prime_list 919 877969 37 candidates eligiblePrimes prime_mem small_cover

private theorem fail_group_0 :
    ([844561, 853751, 861103, 863041, 864779, 870293, 870473, 874189] : List ℕ).all (failsFermat Q 1262) = true := by decide +kernel

private theorem fail_group_1 :
    ([875807] : List ℕ).all (failsFermat Q 1262) = true := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1262) = true := by
  have hcat : candidates = [844561, 853751, 861103, 863041, 864779, 870293, 870473, 874189] ++ [875807] := rfl
  rw [hcat]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨fail_group_0, fail_group_1⟩

theorem exact_value : OeisA38771.a 156 = 877969 := by
  apply exact_from_finite_cover 156 877969 919 Q 1262 37 candidates
  · rw [PrimorialRange.NextTable.prod_nth 156 (by decide), PrimorialRange.NextTable.Qf_eq 156 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 156 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 937) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 156).IsSemiprime := by
  rw [exact_value, show 877969 = 937*937 by decide]
  exact (by norm_num : Nat.Prime 937).mul_isAlmostPrime_two (by norm_num : Nat.Prime 937)

end PrimorialRange.Index156
