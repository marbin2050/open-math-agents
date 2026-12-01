import PrimorialRangeIndex159Fermat4
import PrimorialRangeFiniteCover
import PrimorialRangeNextTable
import PrimorialRangeIndex159Cert12

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index159

theorem exact_value : OeisA38771.a 159 = 1033133 := by
  apply exact_from_finite_cover 159 1033133 941 Q 1292 157 candidates
  · rw [PrimorialRange.NextTable.prod_nth 159 (by decide), PrimorialRange.NextTable.Qf_eq 159 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 159 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 983) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 159).IsSemiprime := by
  rw [exact_value, show 1033133 = 983*1051 by decide]
  exact (by norm_num : Nat.Prime 983).mul_isAlmostPrime_two (by norm_num : Nat.Prime 1051)

end PrimorialRange.Index159
