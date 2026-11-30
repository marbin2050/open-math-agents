import PowerResidueTheoryTwentySeven
import FormalConjectures.OEIS.«212844»

/-! Direct specialization to the pinned official OEIS A212844 definition. -/

namespace PowerResidueTheoryOfficial

theorem twentyseven_ray (v : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*27 := by
  simpa only [OeisA212844.a] using PowerResidueTheoryTwentySeven.twentyseven_ray v

end PowerResidueTheoryOfficial
