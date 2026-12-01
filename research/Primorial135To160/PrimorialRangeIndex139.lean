import PrimorialRangeArithmetic
import PrimorialRangeIndex139Cert10

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialIndex135Verifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index139

private abbrev Q : ℕ := 468405945691230122082552154507771119834390665276571642098039242897988331047759657246743920587707038738581673615379942781905304971093178687760838827377684382162234213457490285552993515609716889055339546621883883956670689571966765071949122838217955191272461334371217858490868099798621835205156211529050798512840706877961950179815310

private def candidates : List ℕ := [654481, 656099, 657721, 664189, 665807, 665831, 667453]

private theorem cover : ∀ i j : Fin 18,
    (PrimorialRange.Tools.isPrimeB (809+i.val) &&
      PrimorialRange.Tools.isPrimeB (809+j.val) &&
      ((809+i.val)*(809+j.val) < 669043)) →
    (809+i.val)*(809+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1097) = true := by decide +kernel

theorem exact_value : OeisA38771.a 139 = 669043 := by
  apply exact_from_finite_cover 139 669043 809 Q 1097 18 candidates
  · rw [prod_nth 139 (by decide), Qf_eq 139 (by decide)]
    decide +kernel
  · rw [nth_P 139 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 809) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 139).IsSemiprime := by
  rw [exact_value, show 669043 = 809*827 by decide]
  exact (by norm_num : Nat.Prime 809).mul_isAlmostPrime_two (by norm_num : Nat.Prime 827)

end PrimorialRange.Index139
