import PrimorialRangeArithmetic
import PrimorialRangeIndex138Cert6

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialIndex135Verifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index138

private abbrev Q : ℕ := 587711349675320102989400444802724115225082390560315736634930041277275195793926797047357491327110462658195324486047607003645301092965092456412595768353430843365413065818682917883304285583082671336687009563216918389800112386407484406460630913698814543629186115898642231481641279546576957597435648091657212688633258316137955056230

private def candidates : List ℕ := [635209, 644773, 646367, 654337]

private theorem cover : ∀ i j : Fin 25,
    (PrimorialRange.Tools.isPrimeB (797+i.val) &&
      PrimorialRange.Tools.isPrimeB (797+j.val) &&
      ((797+i.val)*(797+j.val) < 654481)) →
    (797+i.val)*(797+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1087) = true := by decide +kernel

theorem exact_value : OeisA38771.a 138 = 654481 := by
  apply exact_from_finite_cover 138 654481 797 Q 1087 25 candidates
  · rw [prod_nth 138 (by decide), Qf_eq 138 (by decide)]
    decide +kernel
  · rw [nth_P 138 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 809) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 138).IsSemiprime := by
  rw [exact_value, show 654481 = 809*809 by decide]
  exact (by norm_num : Nat.Prime 809).mul_isAlmostPrime_two (by norm_num : Nat.Prime 809)

end PrimorialRange.Index138
