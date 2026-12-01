import PrimorialRangeIndex160Fermat5
import PrimorialRangeFiniteCover
import PrimorialRangeNextTable
import PrimorialRangeIndex160Cert13

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index160

theorem exact_value : OeisA38771.a 160 = 1060459 := by
  apply exact_from_finite_cover 160 1060459 947 Q 1302 173 candidates
  · rw [PrimorialRange.NextTable.prod_nth 160 (by decide), PrimorialRange.NextTable.Qf_eq 160 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 160 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 1009) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 160).IsSemiprime := by
  rw [exact_value, show 1060459 = 1009*1051 by decide]
  exact (by norm_num : Nat.Prime 1009).mul_isAlmostPrime_two (by norm_num : Nat.Prime 1051)

end PrimorialRange.Index160
