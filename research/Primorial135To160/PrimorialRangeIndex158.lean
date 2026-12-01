import PrimorialRangeFiniteCover
import PrimorialRangeNextTable
import PrimorialRangeIndex158Cert13

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index158

private abbrev Q : ℕ := 27631680301005570202169642222033719734806829871271538073850282942987289910892882262775182840754849342097046228490004228260479971395626128781465963405786830941484433756248854919458381879899555995113998001790836225359407738484091227283526346198482534383496717651299132631651399698128129865808055680738178300145290533171455319408905772413790085808456096265852484336539250855977694324044970

private def candidates : List ℕ := [877969, 881717, 885481, 887339, 891127, 892961, 896773, 896809, 902491, 906079, 908209, 909827, 909947, 913711, 915449, 915749, 919357, 919537, 921071, 921551, 925003, 925219, 925363, 928567, 930901, 931081, 932531, 934189, 935089]

private def eligiblePrimes : List ℕ := [937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

private theorem prime_mem : ∀ i : Fin 63,
    PrimorialRange.Tools.isPrimeB (937+i.val) = true →
    937+i.val ∈ eligiblePrimes := by decide +kernel

private theorem small_cover : ∀ i j : Fin eligiblePrimes.length,
    eligiblePrimes.get i * eligiblePrimes.get j < 936799 →
    eligiblePrimes.get i * eligiblePrimes.get j ∈ candidates := by decide +kernel

private theorem cover : ∀ i j : Fin 63,
    (PrimorialRange.Tools.isPrimeB (937+i.val) &&
      PrimorialRange.Tools.isPrimeB (937+j.val) &&
      ((937+i.val)*(937+j.val) < 936799)) →
    (937+i.val)*(937+j.val) ∈ candidates :=
  cover_by_prime_list 937 936799 63 candidates eligiblePrimes prime_mem small_cover

private theorem fail_group_0 :
    ([877969, 881717, 885481, 887339, 891127, 892961, 896773, 896809] : List ℕ).all (failsFermat Q 1282) = true := by decide +kernel

private theorem fail_group_1 :
    ([902491, 906079, 908209, 909827, 909947, 913711, 915449, 915749] : List ℕ).all (failsFermat Q 1282) = true := by decide +kernel

private theorem fail_group_2 :
    ([919357, 919537, 921071, 921551, 925003, 925219, 925363, 928567] : List ℕ).all (failsFermat Q 1282) = true := by decide +kernel

private theorem fail_group_3 :
    ([930901, 931081, 932531, 934189, 935089] : List ℕ).all (failsFermat Q 1282) = true := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1282) = true := by
  have hcat : candidates = [877969, 881717, 885481, 887339, 891127, 892961, 896773, 896809] ++ [902491, 906079, 908209, 909827, 909947, 913711, 915449, 915749] ++ [919357, 919537, 921071, 921551, 925003, 925219, 925363, 928567] ++ [930901, 931081, 932531, 934189, 935089] := rfl
  rw [hcat]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨fail_group_0, fail_group_1⟩, fail_group_2⟩, fail_group_3⟩

theorem exact_value : OeisA38771.a 158 = 936799 := by
  apply exact_from_finite_cover 158 936799 937 Q 1282 63 candidates
  · rw [PrimorialRange.NextTable.prod_nth 158 (by decide), PrimorialRange.NextTable.Qf_eq 158 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 158 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 953) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 158).IsSemiprime := by
  rw [exact_value, show 936799 = 953*983 by decide]
  exact (by norm_num : Nat.Prime 953).mul_isAlmostPrime_two (by norm_num : Nat.Prime 983)

end PrimorialRange.Index158
