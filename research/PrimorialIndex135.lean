import PrimorialIndex135Arithmetic
import PrimorialIndex135Certificate4

/-!
# A038771: the term at index 135 is semiprime

The certified witness is c = 693347 = 787 * 881. Its sum with the
primorial of the first 135 primes is prime and c < 769^3. The generic
cube criterion then proves semiprimality of the actual least offset.
No exact minimum is asserted here. See the companion source modules
for attribution of the inherited verifier and cube-bound lemmas.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace PrimorialIndex135

theorem prime_sum_135 :
    ((∏ j ∈ Finset.range 135, Nat.nth Nat.Prime j) + 693347).Prime := by
  rw [prod_nth 135 (by decide), Qf_eq 135 (by decide)]
  exact certificate_0

theorem upper_bound_135 : OeisA38771.a 135 ≤ 693347 := by
  unfold OeisA38771.a
  apply Nat.sInf_le
  exact ⟨⟨by decide,
    Nat.not_prime_of_dvd_of_lt (m := 787) (by decide) (by decide) (by decide)⟩,
    prime_sum_135⟩

theorem semiprime_135 : (OeisA38771.a 135).IsSemiprime := by
  apply of_upper_witness (c := 693347) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (m := 787) (by decide) (by decide) (by decide)
  · exact prime_sum_135
  · rw [nth_P 135 (by decide)]
    decide +kernel

end PrimorialIndex135
