import PrimorialRangeFiniteCover
import PrimorialRangeNextTable
import PrimorialRangeIndex155Cert14

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index155

private abbrev Q : ℕ := 35526931048976970374003283769438704464415964035889062271491664255270980656501235673506640685688257468223251750905441260023165173716592707597571046594736378875585406409629648685383853433096484251170380799596186891926911450667549111505270079406814315709450116075676191517234037216091886226870480689706283832347725636582199848636841292935213146403922415369054755368540496730971770

private def candidates : List ℕ := [829921, 837209, 844561, 846319, 853607, 853751, 857251, 861103, 862717, 863041, 864779, 868183, 870293, 870473, 874189, 875807, 877969, 879763, 880937, 881717, 884581, 885337, 885481, 887339, 888673, 890047, 891127, 892349, 892961, 895513, 896773, 896809, 897863, 898343, 902059, 902491, 902801, 903377, 906079, 907633, 908209, 908267, 909827, 909947, 910729, 913207, 913711, 915449, 915749, 916243, 919199, 919357, 919537, 920639, 921071, 921551, 922843, 925003, 925219, 925363, 926213, 927271, 928309, 928567]

private def eligiblePrimes : List ℕ := [911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019]

private theorem prime_mem : ∀ i : Fin 110,
    PrimorialRange.Tools.isPrimeB (911+i.val) = true →
    911+i.val ∈ eligiblePrimes := by decide +kernel

private theorem small_cover : ∀ i j : Fin eligiblePrimes.length,
    eligiblePrimes.get i * eligiblePrimes.get j < 930131 →
    eligiblePrimes.get i * eligiblePrimes.get j ∈ candidates := by decide +kernel

private theorem cover : ∀ i j : Fin 110,
    (PrimorialRange.Tools.isPrimeB (911+i.val) &&
      PrimorialRange.Tools.isPrimeB (911+j.val) &&
      ((911+i.val)*(911+j.val) < 930131)) →
    (911+i.val)*(911+j.val) ∈ candidates :=
  cover_by_prime_list 911 930131 110 candidates eligiblePrimes prime_mem small_cover

private theorem fail_group_0 :
    ([829921, 837209, 844561, 846319, 853607, 853751, 857251, 861103] : List ℕ).all (failsFermat Q 1252) = true := by decide +kernel

private theorem fail_group_1 :
    ([862717, 863041, 864779, 868183, 870293, 870473, 874189, 875807] : List ℕ).all (failsFermat Q 1252) = true := by decide +kernel

private theorem fail_group_2 :
    ([877969, 879763, 880937, 881717, 884581, 885337, 885481, 887339] : List ℕ).all (failsFermat Q 1252) = true := by decide +kernel

private theorem fail_group_3 :
    ([888673, 890047, 891127, 892349, 892961, 895513, 896773, 896809] : List ℕ).all (failsFermat Q 1252) = true := by decide +kernel

private theorem fail_group_4 :
    ([897863, 898343, 902059, 902491, 902801, 903377, 906079, 907633] : List ℕ).all (failsFermat Q 1252) = true := by decide +kernel

private theorem fail_group_5 :
    ([908209, 908267, 909827, 909947, 910729, 913207, 913711, 915449] : List ℕ).all (failsFermat Q 1252) = true := by decide +kernel

private theorem fail_group_6 :
    ([915749, 916243, 919199, 919357, 919537, 920639, 921071, 921551] : List ℕ).all (failsFermat Q 1252) = true := by decide +kernel

private theorem fail_group_7 :
    ([922843, 925003, 925219, 925363, 926213, 927271, 928309, 928567] : List ℕ).all (failsFermat Q 1252) = true := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1252) = true := by
  have hcat : candidates = [829921, 837209, 844561, 846319, 853607, 853751, 857251, 861103] ++ [862717, 863041, 864779, 868183, 870293, 870473, 874189, 875807] ++ [877969, 879763, 880937, 881717, 884581, 885337, 885481, 887339] ++ [888673, 890047, 891127, 892349, 892961, 895513, 896773, 896809] ++ [897863, 898343, 902059, 902491, 902801, 903377, 906079, 907633] ++ [908209, 908267, 909827, 909947, 910729, 913207, 913711, 915449] ++ [915749, 916243, 919199, 919357, 919537, 920639, 921071, 921551] ++ [922843, 925003, 925219, 925363, 926213, 927271, 928309, 928567] := rfl
  rw [hcat]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨fail_group_0, fail_group_1⟩, fail_group_2⟩, fail_group_3⟩, fail_group_4⟩, fail_group_5⟩, fail_group_6⟩, fail_group_7⟩

theorem exact_value : OeisA38771.a 155 = 930131 := by
  apply exact_from_finite_cover 155 930131 911 Q 1252 110 candidates
  · rw [PrimorialRange.NextTable.prod_nth 155 (by decide), PrimorialRange.NextTable.Qf_eq 155 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 155 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 911) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 155).IsSemiprime := by
  rw [exact_value, show 930131 = 911*1021 by decide]
  exact (by norm_num : Nat.Prime 911).mul_isAlmostPrime_two (by norm_num : Nat.Prime 1021)

end PrimorialRange.Index155
