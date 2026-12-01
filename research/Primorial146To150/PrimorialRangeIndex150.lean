import PrimorialRangeNextTable
import PrimorialRangeIndex150Cert11

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index150

private abbrev Q : ℕ := 64727760444696869327356262173332069296794997878059775294531545224069262035627514157021036248727312907391583027586384787638010120014791853884159885279757108688900117388240170662109471830215312607019519181001085017860303682461265538530471552259609648478688137893546325349699378594307518434401199342207086253794155107313022934822862053013778470993217559803389936430

private def candidates : List ℕ := [769129, 772637, 774391, 776161, 777899, 777923, 779689, 781447, 783221, 786769, 795439, 798947, 799067, 800881, 802591, 804413, 804509, 805963, 808057, 809639, 811477, 814733, 815153, 818449, 820307, 821749, 822649, 824023, 825257, 825497, 826277, 827371, 829021, 829921, 830519, 830903, 831119, 833533, 834307, 834667]

private theorem cover : ∀ i j : Fin 76,
    (PrimorialRange.Tools.isPrimeB (877+i.val) &&
      PrimorialRange.Tools.isPrimeB (877+j.val) &&
      ((877+i.val)*(877+j.val) < 835781)) →
    (877+i.val)*(877+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1203) = true := by decide +kernel

theorem exact_value : OeisA38771.a 150 = 835781 := by
  apply exact_from_finite_cover 150 835781 877 Q 1203 76 candidates
  · rw [PrimorialRange.NextTable.prod_nth 150 (by decide), PrimorialRange.NextTable.Qf_eq 150 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 150 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 877) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 150).IsSemiprime := by
  rw [exact_value, show 835781 = 877*953 by decide]
  exact (by norm_num : Nat.Prime 877).mul_isAlmostPrime_two (by norm_num : Nat.Prime 953)

end PrimorialRange.Index150
