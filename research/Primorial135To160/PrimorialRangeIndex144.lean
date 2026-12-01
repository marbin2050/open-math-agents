import PrimorialRangeNextTable
import PrimorialRangeIndex144Cert10

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index144

private abbrev Q : ℕ := 171727669756972376902861738254114655280597474114759472116177793400917216844871513640350014879098605654571658417576687171673403061797149009342311588300977096341524273767934137776255806424522072216733108035072933813297489814109474049970727407109550488178191646465447556477892206443477687876305870160975542239330730972069972474028928388608248065290

private def candidates : List ℕ := [687241, 695531, 703921, 707137, 710453, 712111, 715427, 715667, 719023, 720701, 724057, 727033, 727609, 730349, 731021, 732007, 732727, 734449, 735323, 735803, 736139, 736163, 737881, 739159, 739591, 740837]

private theorem cover : ∀ i j : Fin 66,
    (PrimorialRange.Tools.isPrimeB (829+i.val) &&
      PrimorialRange.Tools.isPrimeB (829+j.val) &&
      ((829+i.val)*(829+j.val) < 741317)) →
    (829+i.val)*(829+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1145) = true := by decide +kernel

theorem exact_value : OeisA38771.a 144 = 741317 := by
  apply exact_from_finite_cover 144 741317 829 Q 1145 66 candidates
  · rw [PrimorialRange.NextTable.prod_nth 144 (by decide), PrimorialRange.NextTable.Qf_eq 144 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 144 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 859) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 144).IsSemiprime := by
  rw [exact_value, show 741317 = 859*863 by decide]
  exact (by norm_num : Nat.Prime 859).mul_isAlmostPrime_two (by norm_num : Nat.Prime 863)

end PrimorialRange.Index144
