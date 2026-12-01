import PrimorialRangeNextTable
import PrimorialRangeIndex141Cert10

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index141

private abbrev Q : ℕ := 307320672562070391868240386020394123952223881097293377808881449226127246012104063359931439553674000409344697477377165079265288686229263443861198593803671345452259705215245918861033492598019641192319221199071394380087682757477822596940747545031962183038670609019621665738000069409775987456267785227998699853476274941923957551026645075690

private def candidates : List ℕ := [674041, 675683, 677329, 678967, 680609, 680621, 682267, 683929, 685583, 687241, 688819, 690497]

private theorem cover : ∀ i j : Fin 25,
    (PrimorialRange.Tools.isPrimeB (821+i.val) &&
      PrimorialRange.Tools.isPrimeB (821+j.val) &&
      ((821+i.val)*(821+j.val) < 693853)) →
    (821+i.val)*(821+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1116) = true := by decide +kernel

theorem exact_value : OeisA38771.a 141 = 693853 := by
  apply exact_from_finite_cover 141 693853 821 Q 1116 25 candidates
  · rw [PrimorialRange.NextTable.prod_nth 141 (by decide), PrimorialRange.NextTable.Qf_eq 141 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 141 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 827) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 141).IsSemiprime := by
  rw [exact_value, show 693853 = 827*839 by decide]
  exact (by norm_num : Nat.Prime 827).mul_isAlmostPrime_two (by norm_num : Nat.Prime 839)

end PrimorialRange.Index141
