import PrimorialRangeNextTable
import PrimorialRangeIndex148Cert13

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index148

private abbrev Q : ℕ := 87314550245976915850245255637375197515765857086859973930898043919226541460168206255921604723387313264624422517743940564748967202984407283097729966100544178386439427921172953894365665201547128430913521720129290192805916608497128136182593347056130708561503564458317191363073258261050965287995822761662131387509196615365657248954039976169140153258616165288790

private def candidates : List ℕ := [737881, 741317, 744769, 753343, 756779, 756851, 758497, 760303, 761933, 762029, 765481, 769129, 772637, 774391, 776161, 777899, 777923, 779113, 779689, 781447, 782549, 782741, 783221, 786193, 786769, 789421, 793097, 795439, 798011, 798947, 799067, 800881, 801727, 802591, 804413, 804509, 804883, 805963, 808057, 808319, 808631, 809639, 811477, 812083, 813473, 814733]

private theorem cover : ∀ i j : Fin 90,
    (PrimorialRange.Tools.isPrimeB (859+i.val) &&
      PrimorialRange.Tools.isPrimeB (859+j.val) &&
      ((859+i.val)*(859+j.val) < 815153)) →
    (859+i.val)*(859+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1184) = true := by decide +kernel

theorem exact_value : OeisA38771.a 148 = 815153 := by
  apply exact_from_finite_cover 148 815153 859 Q 1184 90 candidates
  · rw [PrimorialRange.NextTable.prod_nth 148 (by decide), PrimorialRange.NextTable.Qf_eq 148 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 148 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 887) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 148).IsSemiprime := by
  rw [exact_value, show 815153 = 887*919 by decide]
  exact (by norm_num : Nat.Prime 887).mul_isAlmostPrime_two (by norm_num : Nat.Prime 919)

end PrimorialRange.Index148
