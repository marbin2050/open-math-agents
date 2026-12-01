import PrimorialRangeNextTable
import PrimorialRangeIndex149Cert10

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index149

private abbrev Q : ℕ := 75003198661294170715360674592505294666042871237612717606641419726615599114284489173836658457389702094312378942742044945119362827363605856180950040880367449233951468584287567395260106408128983322154715157591060275620282366699033068980847685121216278654331561869694467380879928846242779182388411752267770861870399892599099576851520339529291391649151285983070610

private def candidates : List ℕ := [744769, 756851, 760303, 762029, 765481, 769129, 772637, 774391, 776161, 777899, 777923, 779689, 781447, 782741]

private theorem cover : ∀ i j : Fin 45,
    (PrimorialRange.Tools.isPrimeB (863+i.val) &&
      PrimorialRange.Tools.isPrimeB (863+j.val) &&
      ((863+i.val)*(863+j.val) < 783221)) →
    (863+i.val)*(863+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1194) = true := by decide +kernel

theorem exact_value : OeisA38771.a 149 = 783221 := by
  apply exact_from_finite_cover 149 783221 863 Q 1194 45 candidates
  · rw [PrimorialRange.NextTable.prod_nth 149 (by decide), PrimorialRange.NextTable.Qf_eq 149 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 149 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 883) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 149).IsSemiprime := by
  rw [exact_value, show 783221 = 883*887 by decide]
  exact (by norm_num : Nat.Prime 883).mul_isAlmostPrime_two (by norm_num : Nat.Prime 887)

end PrimorialRange.Index149
