import PrimorialRangeArithmetic
import PrimorialRangeIndex140Cert10

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialIndex135Verifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index140

private abbrev Q : ℕ := 378940410064205168764784692996786835946022048208746458457313747504472559817637562712615831755454994339512573954842373710561391721614381558398518611348546665169247478687109641012371754128260963245769693217104062120946587863721112943206840376118325749739421219506315247519112292737085064680971375127002095996888131864271217695470585790

private def candidates : List ℕ := [657721, 665831, 667453]

private theorem cover : ∀ i j : Fin 16,
    (PrimorialRange.Tools.isPrimeB (811+i.val) &&
      PrimorialRange.Tools.isPrimeB (811+j.val) &&
      ((811+i.val)*(811+j.val) < 670697)) →
    (811+i.val)*(811+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1106) = true := by decide +kernel

theorem exact_value : OeisA38771.a 140 = 670697 := by
  apply exact_from_finite_cover 140 670697 811 Q 1106 16 candidates
  · rw [prod_nth 140 (by decide), Qf_eq 140 (by decide)]
    decide +kernel
  · rw [nth_P 140 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 811) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 140).IsSemiprime := by
  rw [exact_value, show 670697 = 811*827 by decide]
  exact (by norm_num : Nat.Prime 811).mul_isAlmostPrime_two (by norm_num : Nat.Prime 827)

end PrimorialRange.Index140
