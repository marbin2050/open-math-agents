import PrimorialRangeArithmetic
import PrimorialRangeIndex136Cert5

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialIndex135Verifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index136

private abbrev Q : ℕ := 966072792968730392469808457293115512631823389063740729669105567800949116207463778390037151787554327449441727696753366072621399640939346621296908804873224246143119787456062236904853095635714696510216979282054140438332660563404160437741749275827301251463688094370917827835643040854008553610392106023754728254960143594960730

private def candidates : List ℕ := [597529, 608351, 616081, 619369, 625357, 626903, 627239, 634633, 635209, 636179, 636683]

private theorem cover : ∀ i j : Fin 53,
    (PrimorialRange.Tools.isPrimeB (773+i.val) &&
      PrimorialRange.Tools.isPrimeB (773+j.val) &&
      ((773+i.val)*(773+j.val) < 638257)) →
    (773+i.val)*(773+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1068) = true := by decide +kernel

theorem exact_value : OeisA38771.a 136 = 638257 := by
  apply exact_from_finite_cover 136 638257 773 Q 1068 53 candidates
  · rw [prod_nth 136 (by decide), Qf_eq 136 (by decide)]
    decide +kernel
  · rw [nth_P 136 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 787) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 136).IsSemiprime := by
  rw [exact_value, show 638257 = 787*811 by decide]
  exact (by norm_num : Nat.Prime 787).mul_isAlmostPrime_two (by norm_num : Nat.Prime 811)

end PrimorialRange.Index136
