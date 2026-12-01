import PrimorialRangeNextTable
import PrimorialRangeIndex142Cert9

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index142

private abbrev Q : ℕ := 252310272173459791723825356922743575764775806380877863181091669814650468975937436018503711873566354336071996628926652530076802011394225287410044045512814174616305217981716899384908497422974125418894080604437614786051987543889292352088353734471240952274748570005109387570898056985426085701595851672186932579704021727319569149392875607141490

private def candidates : List ℕ := [677329, 680621, 682267, 683929, 685583, 687241, 690497, 693853, 695531, 702019, 703921, 705311, 705431, 706957, 707137, 708739, 710249, 710393, 710453, 712111, 713701, 715427, 715667, 719023, 720701, 721771, 724057, 725063, 725279, 726709, 727033, 727609, 728587, 730001, 730241, 730349, 731021, 732007, 732727, 733549, 734449, 735323, 735803, 736139, 736163, 737881, 739159, 739591, 740837, 741317]

private theorem cover : ∀ i j : Fin 82,
    (PrimorialRange.Tools.isPrimeB (823+i.val) &&
      PrimorialRange.Tools.isPrimeB (823+j.val) &&
      ((823+i.val)*(823+j.val) < 744193)) →
    (823+i.val)*(823+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1126) = true := by decide +kernel

theorem exact_value : OeisA38771.a 142 = 744193 := by
  apply exact_from_finite_cover 142 744193 823 Q 1126 82 candidates
  · rw [PrimorialRange.NextTable.prod_nth 142 (by decide), PrimorialRange.NextTable.Qf_eq 142 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 142 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 839) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 142).IsSemiprime := by
  rw [exact_value, show 744193 = 839*887 by decide]
  exact (by norm_num : Nat.Prime 839).mul_isAlmostPrime_two (by norm_num : Nat.Prime 887)

end PrimorialRange.Index142
