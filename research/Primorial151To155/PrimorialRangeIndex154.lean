import PrimorialRangeFiniteCover
import PrimorialRangeNextTable
import PrimorialRangeIndex154Cert13

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index154

private abbrev Q : ℕ := 39169714497218269431095130947561967435960269058312086297124216378468556401875673289422977602743393018989252206069946262429068548750377847406362785661230847712883579282943383335594105218408472162260618301649599660338380871739304422828302182366939708610198584427426892521757483148943645233594796791296895074253280745956118906986594589785240514227036841641736224221103083496110

private def candidates : List ℕ := [822649, 826277, 829921, 833533, 837209, 842603, 844561, 846319, 849859, 853487, 853607, 853751, 857251, 858929, 861103, 862717, 863041, 864371, 864779, 868183, 870293]

private def eligiblePrimes : List ℕ := [907, 911, 919, 929, 937, 941, 947, 953]

private theorem prime_mem : ∀ i : Fin 53,
    PrimorialRange.Tools.isPrimeB (907+i.val) = true →
    907+i.val ∈ eligiblePrimes := by decide +kernel

private theorem small_cover : ∀ i j : Fin eligiblePrimes.length,
    eligiblePrimes.get i * eligiblePrimes.get j < 870473 →
    eligiblePrimes.get i * eligiblePrimes.get j ∈ candidates := by decide +kernel

private theorem cover : ∀ i j : Fin 53,
    (PrimorialRange.Tools.isPrimeB (907+i.val) &&
      PrimorialRange.Tools.isPrimeB (907+j.val) &&
      ((907+i.val)*(907+j.val) < 870473)) →
    (907+i.val)*(907+j.val) ∈ candidates :=
  cover_by_prime_list 907 870473 53 candidates eligiblePrimes prime_mem small_cover

private theorem fail_group_0 :
    ([822649, 826277, 829921, 833533, 837209, 842603, 844561, 846319] : List ℕ).all (failsFermat Q 1243) = true := by decide +kernel

private theorem fail_group_1 :
    ([849859, 853487, 853607, 853751, 857251, 858929, 861103, 862717] : List ℕ).all (failsFermat Q 1243) = true := by decide +kernel

private theorem fail_group_2 :
    ([863041, 864371, 864779, 868183, 870293] : List ℕ).all (failsFermat Q 1243) = true := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1243) = true := by
  have hcat : candidates = [822649, 826277, 829921, 833533, 837209, 842603, 844561, 846319] ++ [849859, 853487, 853607, 853751, 857251, 858929, 861103, 862717] ++ [863041, 864371, 864779, 868183, 870293] := rfl
  rw [hcat]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨fail_group_0, fail_group_1⟩, fail_group_2⟩

theorem exact_value : OeisA38771.a 154 = 870473 := by
  apply exact_from_finite_cover 154 870473 907 Q 1243 53 candidates
  · rw [PrimorialRange.NextTable.prod_nth 154 (by decide), PrimorialRange.NextTable.Qf_eq 154 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 154 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 929) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 154).IsSemiprime := by
  rw [exact_value, show 870473 = 929*937 by decide]
  exact (by norm_num : Nat.Prime 929).mul_isAlmostPrime_two (by norm_num : Nat.Prime 937)

end PrimorialRange.Index154
