import PrimorialRangeArithmetic
import PrimorialRangeIndex137Cert7

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialIndex135Verifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index137

private abbrev Q : ℕ := 746774268964828593379161937487578291264399479746271584034218603910133666828369500695498718331779495118418455509590351974136341922446114938262510506167002342268631595703536109127451442926407460402397724985027850558831146615511416018374372190214503867381430896948719480916952070580148611940833097956362404941084190998904644290

private def candidates : List ℕ := [619369, 627239, 635209, 636683, 638257, 644773, 646127, 646367, 647701, 650849, 652423, 654337, 654481, 655931, 656099, 657721, 659119, 660293, 660713, 664189, 665807, 665831, 667453, 668683, 669043, 670661, 670697, 671311, 672319, 674041, 674459, 675683, 676033, 677329, 678751, 678967, 679181, 679841, 680429, 680609, 680621, 682267, 683029, 683929, 684623, 685583, 687241, 687811, 688819, 690077, 690199, 690497, 691783, 693313, 693347, 693853, 694921, 694931, 695027, 695531, 696649]

private theorem cover : ∀ i j : Fin 100,
    (PrimorialRange.Tools.isPrimeB (787+i.val) &&
      PrimorialRange.Tools.isPrimeB (787+j.val) &&
      ((787+i.val)*(787+j.val) < 698069)) →
    (787+i.val)*(787+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1077) = true := by decide +kernel

theorem exact_value : OeisA38771.a 137 = 698069 := by
  apply exact_from_finite_cover 137 698069 787 Q 1077 100 candidates
  · rw [prod_nth 137 (by decide), Qf_eq 137 (by decide)]
    decide +kernel
  · rw [nth_P 137 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 787) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 137).IsSemiprime := by
  rw [exact_value, show 698069 = 787*887 by decide]
  exact (by norm_num : Nat.Prime 787).mul_isAlmostPrime_two (by norm_num : Nat.Prime 887)

end PrimorialRange.Index137
