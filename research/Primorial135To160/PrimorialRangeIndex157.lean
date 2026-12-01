import PrimorialRangeFiniteCover
import PrimorialRangeNextTable
import PrimorialRangeIndex157Cert13

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index157

private abbrev Q : ℕ := 29743466416582960389848915201328008325949224834522645935253264739491162444448743016980821141824380346713720375123793571862734091922094864135054858348532649022049982514799628546241530548869274483438103338849124031603237608701928124094215657910099606440793022229600788623951991063647071976112008267748308180996007032477346953077401262016996863087681481448710962687340420727640144589930

private def candidates : List ℕ := [863041, 870473, 874189, 877969, 879763, 881717, 885337, 885481, 887339, 891127, 892961, 896773, 896809, 898343, 902059, 902491, 906079, 907633, 908209, 909827, 909947, 913207, 913711, 915449, 915749, 919357, 919537, 920639, 921071, 921551, 925003, 925219, 925363, 926213, 928567, 930901, 931081, 932531, 934189, 935089, 936799, 937361, 938177, 938477, 938957, 941077, 942841, 944159, 944423, 944759, 945433, 946651]

private def eligiblePrimes : List ℕ := [929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019]

private theorem prime_mem : ∀ i : Fin 92,
    PrimorialRange.Tools.isPrimeB (929+i.val) = true →
    929+i.val ∈ eligiblePrimes := by decide +kernel

private theorem small_cover : ∀ i j : Fin eligiblePrimes.length,
    eligiblePrimes.get i * eligiblePrimes.get j < 948509 →
    eligiblePrimes.get i * eligiblePrimes.get j ∈ candidates := by decide +kernel

private theorem cover : ∀ i j : Fin 92,
    (PrimorialRange.Tools.isPrimeB (929+i.val) &&
      PrimorialRange.Tools.isPrimeB (929+j.val) &&
      ((929+i.val)*(929+j.val) < 948509)) →
    (929+i.val)*(929+j.val) ∈ candidates :=
  cover_by_prime_list 929 948509 92 candidates eligiblePrimes prime_mem small_cover

private theorem fail_group_0 :
    ([863041, 870473, 874189, 877969, 879763, 881717, 885337, 885481] : List ℕ).all (failsFermat Q 1272) = true := by decide +kernel

private theorem fail_group_1 :
    ([887339, 891127, 892961, 896773, 896809, 898343, 902059, 902491] : List ℕ).all (failsFermat Q 1272) = true := by decide +kernel

private theorem fail_group_2 :
    ([906079, 907633, 908209, 909827, 909947, 913207, 913711, 915449] : List ℕ).all (failsFermat Q 1272) = true := by decide +kernel

private theorem fail_group_3 :
    ([915749, 919357, 919537, 920639, 921071, 921551, 925003, 925219] : List ℕ).all (failsFermat Q 1272) = true := by decide +kernel

private theorem fail_group_4 :
    ([925363, 926213, 928567, 930901, 931081, 932531, 934189, 935089] : List ℕ).all (failsFermat Q 1272) = true := by decide +kernel

private theorem fail_group_5 :
    ([936799, 937361, 938177, 938477, 938957, 941077, 942841, 944159] : List ℕ).all (failsFermat Q 1272) = true := by decide +kernel

private theorem fail_group_6 :
    ([944423, 944759, 945433, 946651] : List ℕ).all (failsFermat Q 1272) = true := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1272) = true := by
  have hcat : candidates = [863041, 870473, 874189, 877969, 879763, 881717, 885337, 885481] ++ [887339, 891127, 892961, 896773, 896809, 898343, 902059, 902491] ++ [906079, 907633, 908209, 909827, 909947, 913207, 913711, 915449] ++ [915749, 919357, 919537, 920639, 921071, 921551, 925003, 925219] ++ [925363, 926213, 928567, 930901, 931081, 932531, 934189, 935089] ++ [936799, 937361, 938177, 938477, 938957, 941077, 942841, 944159] ++ [944423, 944759, 945433, 946651] := rfl
  rw [hcat]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨fail_group_0, fail_group_1⟩, fail_group_2⟩, fail_group_3⟩, fail_group_4⟩, fail_group_5⟩, fail_group_6⟩

theorem exact_value : OeisA38771.a 157 = 948509 := by
  apply exact_from_finite_cover 157 948509 929 Q 1272 92 candidates
  · rw [PrimorialRange.NextTable.prod_nth 157 (by decide), PrimorialRange.NextTable.Qf_eq 157 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 157 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 929) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 157).IsSemiprime := by
  rw [exact_value, show 948509 = 929*1021 by decide]
  exact (by norm_num : Nat.Prime 929).mul_isAlmostPrime_two (by norm_num : Nat.Prime 1021)

end PrimorialRange.Index157
