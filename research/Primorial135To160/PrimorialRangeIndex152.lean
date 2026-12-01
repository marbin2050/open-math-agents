import PrimorialRangeFiniteCover
import PrimorialRangeNextTable
import PrimorialRangeIndex152Cert15

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index152

private abbrev Q : ℕ := 50011062646709255026480560336816770025267796775510470604240969507289202411421135655738262384107924862828310535685261583166269225097868733609495641282895693186065719998497720739860275986482068486749740241451135324944531456305824821893567948723208019971628166797655952179215678778969978120600439456164856501872754619649012101292731668054406756492786635753811790313465910

private def candidates : List ℕ := [779689, 783221, 786769, 800881, 804413, 804509, 808057, 811477, 815153, 820307, 822649, 824023, 826277, 827371, 829921, 830903, 831119, 833533, 834667, 836201, 837209, 839989, 841499, 842603, 844561, 845311, 846319, 849859, 853487, 853607, 853751, 853861, 857251, 857393, 857729, 858929, 861103, 861277, 862691, 862717, 863041, 864371, 864779, 866599, 867989, 868183, 870293, 870473, 871921, 874189, 875053, 875807, 877069, 877969, 879017, 879763, 880351, 880697, 880937, 881717, 884339, 884581, 885337, 885481, 886139, 887339, 888673, 890047, 890947]

private def eligiblePrimes : List ℕ := [883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009]

private theorem prime_mem : ∀ i : Fin 127,
    PrimorialRange.Tools.isPrimeB (883+i.val) = true →
    883+i.val ∈ eligiblePrimes := by decide +kernel

private theorem small_cover : ∀ i j : Fin eligiblePrimes.length,
    eligiblePrimes.get i * eligiblePrimes.get j < 891127 →
    eligiblePrimes.get i * eligiblePrimes.get j ∈ candidates := by decide +kernel

private theorem cover : ∀ i j : Fin 127,
    (PrimorialRange.Tools.isPrimeB (883+i.val) &&
      PrimorialRange.Tools.isPrimeB (883+j.val) &&
      ((883+i.val)*(883+j.val) < 891127)) →
    (883+i.val)*(883+j.val) ∈ candidates :=
  cover_by_prime_list 883 891127 127 candidates eligiblePrimes prime_mem small_cover

private theorem fail_group_0 :
    ([779689, 783221, 786769, 800881, 804413, 804509, 808057, 811477] : List ℕ).all (failsFermat Q 1223) = true := by decide +kernel

private theorem fail_group_1 :
    ([815153, 820307, 822649, 824023, 826277, 827371, 829921, 830903] : List ℕ).all (failsFermat Q 1223) = true := by decide +kernel

private theorem fail_group_2 :
    ([831119, 833533, 834667, 836201, 837209, 839989, 841499, 842603] : List ℕ).all (failsFermat Q 1223) = true := by decide +kernel

private theorem fail_group_3 :
    ([844561, 845311, 846319, 849859, 853487, 853607, 853751, 853861] : List ℕ).all (failsFermat Q 1223) = true := by decide +kernel

private theorem fail_group_4 :
    ([857251, 857393, 857729, 858929, 861103, 861277, 862691, 862717] : List ℕ).all (failsFermat Q 1223) = true := by decide +kernel

private theorem fail_group_5 :
    ([863041, 864371, 864779, 866599, 867989, 868183, 870293, 870473] : List ℕ).all (failsFermat Q 1223) = true := by decide +kernel

private theorem fail_group_6 :
    ([871921, 874189, 875053, 875807, 877069, 877969, 879017, 879763] : List ℕ).all (failsFermat Q 1223) = true := by decide +kernel

private theorem fail_group_7 :
    ([880351, 880697, 880937, 881717, 884339, 884581, 885337, 885481] : List ℕ).all (failsFermat Q 1223) = true := by decide +kernel

private theorem fail_group_8 :
    ([886139, 887339, 888673, 890047, 890947] : List ℕ).all (failsFermat Q 1223) = true := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1223) = true := by
  have hcat : candidates = [779689, 783221, 786769, 800881, 804413, 804509, 808057, 811477] ++ [815153, 820307, 822649, 824023, 826277, 827371, 829921, 830903] ++ [831119, 833533, 834667, 836201, 837209, 839989, 841499, 842603] ++ [844561, 845311, 846319, 849859, 853487, 853607, 853751, 853861] ++ [857251, 857393, 857729, 858929, 861103, 861277, 862691, 862717] ++ [863041, 864371, 864779, 866599, 867989, 868183, 870293, 870473] ++ [871921, 874189, 875053, 875807, 877069, 877969, 879017, 879763] ++ [880351, 880697, 880937, 881717, 884339, 884581, 885337, 885481] ++ [886139, 887339, 888673, 890047, 890947] := rfl
  rw [hcat]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨fail_group_0, fail_group_1⟩, fail_group_2⟩, fail_group_3⟩, fail_group_4⟩, fail_group_5⟩, fail_group_6⟩, fail_group_7⟩, fail_group_8⟩

theorem exact_value : OeisA38771.a 152 = 891127 := by
  apply exact_from_finite_cover 152 891127 883 Q 1223 127 candidates
  · rw [PrimorialRange.NextTable.prod_nth 152 (by decide), PrimorialRange.NextTable.Qf_eq 152 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 152 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 941) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 152).IsSemiprime := by
  rw [exact_value, show 891127 = 941*947 by decide]
  exact (by norm_num : Nat.Prime 941).mul_isAlmostPrime_two (by norm_num : Nat.Prime 947)

end PrimorialRange.Index152
