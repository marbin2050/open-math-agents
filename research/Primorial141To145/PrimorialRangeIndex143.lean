import PrimorialRangeNextTable
import PrimorialRangeIndex143Cert11

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index143

private abbrev Q : ℕ := 207651353998757408588708268747417962854410488651462481398038444257457335967196509843228554871945109618587253225606635032253208055377447411538466249457046065709219194398953008193779693379107705219749828337452156968920785748620887605768715123469831303722118073114205025970849100899005668532413385926209845513096409881584005409950336624677446270

private def candidates : List ℕ := [683929, 685583, 687241, 693853, 695531, 703921, 705431, 707137, 708739, 710393, 710453, 712111, 713701, 715427, 715667, 719023, 720701, 724057, 725279, 727033]

private theorem cover : ∀ i j : Fin 53,
    (PrimorialRange.Tools.isPrimeB (827+i.val) &&
      PrimorialRange.Tools.isPrimeB (827+j.val) &&
      ((827+i.val)*(827+j.val) < 727609)) →
    (827+i.val)*(827+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1135) = true := by decide +kernel

theorem exact_value : OeisA38771.a 143 = 727609 := by
  apply exact_from_finite_cover 143 727609 827 Q 1135 53 candidates
  · rw [PrimorialRange.NextTable.prod_nth 143 (by decide), PrimorialRange.NextTable.Qf_eq 143 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 143 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 853) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 143).IsSemiprime := by
  rw [exact_value, show 727609 = 853*853 by decide]
  exact (by norm_num : Nat.Prime 853).mul_isAlmostPrime_two (by norm_num : Nat.Prime 853)

end PrimorialRange.Index143
