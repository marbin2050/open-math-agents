import PrimorialRangeNextTable
import PrimorialRangeIndex147Cert13

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index147

private abbrev Q : ℕ := 101883955946297451400519551502188095117579763228541393151572980069109149895178770426979702127639805442968987768662707776836601170343532419017187825088149566378575761868346503960753401635410884983563035846125192757066413778876462235919012073577748784785885139391268601357144992136582223206529548146630258328482143075105784421183243846171692127489633798470

private def candidates : List ℕ := [734449, 736163, 737881, 739591, 741317, 744769, 751589, 753343, 755017, 756731, 756779, 756851, 758497, 760159, 760303, 761933, 762029, 765481, 769129, 772637, 774391, 776161, 777299, 777899, 777923, 779113, 779689, 780727, 781447, 782549, 782741, 783221, 786193, 786769, 787583, 789421, 793097, 795439, 796153, 798011, 798947, 799067, 800881, 801727, 802591, 803009]

private theorem cover : ∀ i j : Fin 82,
    (PrimorialRange.Tools.isPrimeB (857+i.val) &&
      PrimorialRange.Tools.isPrimeB (857+j.val) &&
      ((857+i.val)*(857+j.val) < 804413)) →
    (857+i.val)*(857+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1174) = true := by decide +kernel

theorem exact_value : OeisA38771.a 147 = 804413 := by
  apply exact_from_finite_cover 147 804413 857 Q 1174 82 candidates
  · rw [PrimorialRange.NextTable.prod_nth 147 (by decide), PrimorialRange.NextTable.Qf_eq 147 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 147 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 883) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 147).IsSemiprime := by
  rw [exact_value, show 804413 = 883*911 by decide]
  exact (by norm_num : Nat.Prime 883).mul_isAlmostPrime_two (by norm_num : Nat.Prime 911)

end PrimorialRange.Index147
