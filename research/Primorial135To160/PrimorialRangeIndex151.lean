import PrimorialRangeFiniteCover
import PrimorialRangeNextTable
import PrimorialRangeIndex151Cert13

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index151

private abbrev Q : ℕ := 56766245909999154400091441926012224773289213139058422933304165161508742805245329915707448790133853419782418315193259458758534875252972455856408219390346984320165402949486629670670006795098829156356118321737951560663486329518529877291223551331677661715809496932640127331686355027207693666969851823115614644577474029113521113839650020493083719061051799947572974249110

private def candidates : List ℕ := [776161, 777923, 779689, 781447, 783221, 786769, 799067, 800881, 802591, 804413, 804509, 808057, 809639, 811477, 815153, 818449, 820307, 822649, 824023, 825497, 826277, 827371, 829021, 829921, 830903, 831119, 833533, 834307, 834667, 836201, 837209, 839593, 839989, 841499, 842603, 844561, 845311, 846319, 849859, 851927, 853487, 853607, 853751, 853861, 855451, 857251, 857393, 857729, 858929, 860737, 861103, 861277, 862691, 862717, 863041, 864371, 864779, 866023, 866599, 867989, 868183, 870293, 870473, 871921, 873071, 874189, 875053, 875807, 877069, 877969, 878357, 879017, 879763, 880351, 880697, 880937, 881717, 884339, 884581, 885337, 885481, 886139, 887339, 888673, 888929, 890047, 890947, 891127, 891581, 892349, 892453, 892961, 894479, 894983, 895513, 896773, 896809, 897739, 897863]

private def eligiblePrimes : List ℕ := [881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019]

private theorem prime_mem : ∀ i : Fin 139,
    PrimorialRange.Tools.isPrimeB (881+i.val) = true →
    881+i.val ∈ eligiblePrimes := by decide +kernel

private theorem small_cover : ∀ i j : Fin eligiblePrimes.length,
    eligiblePrimes.get i * eligiblePrimes.get j < 898343 →
    eligiblePrimes.get i * eligiblePrimes.get j ∈ candidates := by decide +kernel

private theorem cover : ∀ i j : Fin 139,
    (PrimorialRange.Tools.isPrimeB (881+i.val) &&
      PrimorialRange.Tools.isPrimeB (881+j.val) &&
      ((881+i.val)*(881+j.val) < 898343)) →
    (881+i.val)*(881+j.val) ∈ candidates :=
  cover_by_prime_list 881 898343 139 candidates eligiblePrimes prime_mem small_cover

private theorem fail_group_0 :
    ([776161, 777923, 779689, 781447, 783221, 786769, 799067, 800881] : List ℕ).all (failsFermat Q 1213) = true := by decide +kernel

private theorem fail_group_1 :
    ([802591, 804413, 804509, 808057, 809639, 811477, 815153, 818449] : List ℕ).all (failsFermat Q 1213) = true := by decide +kernel

private theorem fail_group_2 :
    ([820307, 822649, 824023, 825497, 826277, 827371, 829021, 829921] : List ℕ).all (failsFermat Q 1213) = true := by decide +kernel

private theorem fail_group_3 :
    ([830903, 831119, 833533, 834307, 834667, 836201, 837209, 839593] : List ℕ).all (failsFermat Q 1213) = true := by decide +kernel

private theorem fail_group_4 :
    ([839989, 841499, 842603, 844561, 845311, 846319, 849859, 851927] : List ℕ).all (failsFermat Q 1213) = true := by decide +kernel

private theorem fail_group_5 :
    ([853487, 853607, 853751, 853861, 855451, 857251, 857393, 857729] : List ℕ).all (failsFermat Q 1213) = true := by decide +kernel

private theorem fail_group_6 :
    ([858929, 860737, 861103, 861277, 862691, 862717, 863041, 864371] : List ℕ).all (failsFermat Q 1213) = true := by decide +kernel

private theorem fail_group_7 :
    ([864779, 866023, 866599, 867989, 868183, 870293, 870473, 871921] : List ℕ).all (failsFermat Q 1213) = true := by decide +kernel

private theorem fail_group_8 :
    ([873071, 874189, 875053, 875807, 877069, 877969, 878357, 879017] : List ℕ).all (failsFermat Q 1213) = true := by decide +kernel

private theorem fail_group_9 :
    ([879763, 880351, 880697, 880937, 881717, 884339, 884581, 885337] : List ℕ).all (failsFermat Q 1213) = true := by decide +kernel

private theorem fail_group_10 :
    ([885481, 886139, 887339, 888673, 888929, 890047, 890947, 891127] : List ℕ).all (failsFermat Q 1213) = true := by decide +kernel

private theorem fail_group_11 :
    ([891581, 892349, 892453, 892961, 894479, 894983, 895513, 896773] : List ℕ).all (failsFermat Q 1213) = true := by decide +kernel

private theorem fail_group_12 :
    ([896809, 897739, 897863] : List ℕ).all (failsFermat Q 1213) = true := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1213) = true := by
  have hcat : candidates = [776161, 777923, 779689, 781447, 783221, 786769, 799067, 800881] ++ [802591, 804413, 804509, 808057, 809639, 811477, 815153, 818449] ++ [820307, 822649, 824023, 825497, 826277, 827371, 829021, 829921] ++ [830903, 831119, 833533, 834307, 834667, 836201, 837209, 839593] ++ [839989, 841499, 842603, 844561, 845311, 846319, 849859, 851927] ++ [853487, 853607, 853751, 853861, 855451, 857251, 857393, 857729] ++ [858929, 860737, 861103, 861277, 862691, 862717, 863041, 864371] ++ [864779, 866023, 866599, 867989, 868183, 870293, 870473, 871921] ++ [873071, 874189, 875053, 875807, 877069, 877969, 878357, 879017] ++ [879763, 880351, 880697, 880937, 881717, 884339, 884581, 885337] ++ [885481, 886139, 887339, 888673, 888929, 890047, 890947, 891127] ++ [891581, 892349, 892453, 892961, 894479, 894983, 895513, 896773] ++ [896809, 897739, 897863] := rfl
  rw [hcat]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fail_group_0, fail_group_1⟩, fail_group_2⟩, fail_group_3⟩, fail_group_4⟩, fail_group_5⟩, fail_group_6⟩, fail_group_7⟩, fail_group_8⟩, fail_group_9⟩, fail_group_10⟩, fail_group_11⟩, fail_group_12⟩

theorem exact_value : OeisA38771.a 151 = 898343 := by
  apply exact_from_finite_cover 151 898343 881 Q 1213 139 candidates
  · rw [PrimorialRange.NextTable.prod_nth 151 (by decide), PrimorialRange.NextTable.Qf_eq 151 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 151 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 929) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 151).IsSemiprime := by
  rw [exact_value, show 898343 = 929*967 by decide]
  exact (by norm_num : Nat.Prime 929).mul_isAlmostPrime_two (by norm_num : Nat.Prime 967)

end PrimorialRange.Index151
