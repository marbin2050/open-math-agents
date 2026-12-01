import PrimorialRangeFiniteCover
import PrimorialRangeNextTable
import PrimorialRangeIndex146Cert12

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index146

private abbrev Q : ℕ := 119441917873736754279624327669622620301969241768512770400437256821933352749330328753786286198874332289529880150835530805201173704974832847616867321322566900795516719658084998781656977298254261410976595364742312728096616387897376595450190004194312760593065814057759204404624844239838479726294898178933479869263942643734800024833814591057083385099218990

private def candidates : List ℕ := [727609, 731021, 732727, 734449, 736139, 736163, 737881, 739591, 741317, 744769, 748081, 751493, 751589, 753199, 753343, 755017, 756611, 756731, 756779, 756851, 758497, 760159, 760303, 761933, 762029, 765481, 769129, 772637, 773671, 774391, 776161, 777083, 777299, 777899, 777923, 779113, 779689, 780727, 781447, 782549, 782741, 783221, 783907, 786193, 786769, 787583, 789421, 792437, 793097, 795439, 796153, 798011, 798947, 799067, 799261, 800881, 801727, 802591, 802673, 803009, 804413, 804509, 804883, 805963, 806437, 807791, 808057, 808319, 808631, 809639, 811477, 811579, 812083, 812909, 813473, 814733, 815153, 816721, 817261, 818449, 818627, 820307, 821749, 822439, 822649, 824023]

private def eligiblePrimes : List ℕ := [853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953]

private theorem prime_mem : ∀ i : Fin 114,
    PrimorialRange.Tools.isPrimeB (853+i.val) = true →
    853+i.val ∈ eligiblePrimes := by decide +kernel

private theorem small_cover : ∀ i j : Fin eligiblePrimes.length,
    eligiblePrimes.get i * eligiblePrimes.get j < 824851 →
    eligiblePrimes.get i * eligiblePrimes.get j ∈ candidates := by decide +kernel

private theorem cover : ∀ i j : Fin 114,
    (PrimorialRange.Tools.isPrimeB (853+i.val) &&
      PrimorialRange.Tools.isPrimeB (853+j.val) &&
      ((853+i.val)*(853+j.val) < 824851)) →
    (853+i.val)*(853+j.val) ∈ candidates :=
  cover_by_prime_list 853 824851 114 candidates eligiblePrimes prime_mem small_cover

private theorem fail_group_0 :
    ([727609, 731021, 732727, 734449, 736139, 736163, 737881, 739591] : List ℕ).all (failsFermat Q 1164) = true := by decide +kernel

private theorem fail_group_1 :
    ([741317, 744769, 748081, 751493, 751589, 753199, 753343, 755017] : List ℕ).all (failsFermat Q 1164) = true := by decide +kernel

private theorem fail_group_2 :
    ([756611, 756731, 756779, 756851, 758497, 760159, 760303, 761933] : List ℕ).all (failsFermat Q 1164) = true := by decide +kernel

private theorem fail_group_3 :
    ([762029, 765481, 769129, 772637, 773671, 774391, 776161, 777083] : List ℕ).all (failsFermat Q 1164) = true := by decide +kernel

private theorem fail_group_4 :
    ([777299, 777899, 777923, 779113, 779689, 780727, 781447, 782549] : List ℕ).all (failsFermat Q 1164) = true := by decide +kernel

private theorem fail_group_5 :
    ([782741, 783221, 783907, 786193, 786769, 787583, 789421, 792437] : List ℕ).all (failsFermat Q 1164) = true := by decide +kernel

private theorem fail_group_6 :
    ([793097, 795439, 796153, 798011, 798947, 799067, 799261, 800881] : List ℕ).all (failsFermat Q 1164) = true := by decide +kernel

private theorem fail_group_7 :
    ([801727, 802591, 802673, 803009, 804413, 804509, 804883, 805963] : List ℕ).all (failsFermat Q 1164) = true := by decide +kernel

private theorem fail_group_8 :
    ([806437, 807791, 808057, 808319, 808631, 809639, 811477, 811579] : List ℕ).all (failsFermat Q 1164) = true := by decide +kernel

private theorem fail_group_9 :
    ([812083, 812909, 813473, 814733, 815153, 816721, 817261, 818449] : List ℕ).all (failsFermat Q 1164) = true := by decide +kernel

private theorem fail_group_10 :
    ([818627, 820307, 821749, 822439, 822649, 824023] : List ℕ).all (failsFermat Q 1164) = true := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1164) = true := by
  have hcat : candidates = [727609, 731021, 732727, 734449, 736139, 736163, 737881, 739591] ++ [741317, 744769, 748081, 751493, 751589, 753199, 753343, 755017] ++ [756611, 756731, 756779, 756851, 758497, 760159, 760303, 761933] ++ [762029, 765481, 769129, 772637, 773671, 774391, 776161, 777083] ++ [777299, 777899, 777923, 779113, 779689, 780727, 781447, 782549] ++ [782741, 783221, 783907, 786193, 786769, 787583, 789421, 792437] ++ [793097, 795439, 796153, 798011, 798947, 799067, 799261, 800881] ++ [801727, 802591, 802673, 803009, 804413, 804509, 804883, 805963] ++ [806437, 807791, 808057, 808319, 808631, 809639, 811477, 811579] ++ [812083, 812909, 813473, 814733, 815153, 816721, 817261, 818449] ++ [818627, 820307, 821749, 822439, 822649, 824023] := rfl
  rw [hcat]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨fail_group_0, fail_group_1⟩, fail_group_2⟩, fail_group_3⟩, fail_group_4⟩, fail_group_5⟩, fail_group_6⟩, fail_group_7⟩, fail_group_8⟩, fail_group_9⟩, fail_group_10⟩

theorem exact_value : OeisA38771.a 146 = 824851 := by
  apply exact_from_finite_cover 146 824851 853 Q 1164 114 candidates
  · rw [PrimorialRange.NextTable.prod_nth 146 (by decide), PrimorialRange.NextTable.Qf_eq 146 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 146 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 853) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 146).IsSemiprime := by
  rw [exact_value, show 824851 = 853*967 by decide]
  exact (by norm_num : Nat.Prime 853).mul_isAlmostPrime_two (by norm_num : Nat.Prime 967)

end PrimorialRange.Index146
