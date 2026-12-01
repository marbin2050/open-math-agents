import PrimorialRangeFiniteCover
import PrimorialRangeNextTable
import PrimorialRangeIndex153Cert11

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index153

private abbrev Q : ℕ := 44159768317044272188382334777409207932311464552775745543544776074936365729284862784016885685167297653877398203010085977935815725761418091777184651252796897083296030758673487413296623696063666473800020633201352491926021275918043317732020498722592681634947671282330205774247444361830490680490188039793568291153642329150077685441482062892041165983130599370615810846790398530

private def candidates : List ℕ := [786769, 804509, 808057, 815153]

private def eligiblePrimes : List ℕ := [887, 907, 911, 919]

private theorem prime_mem : ∀ i : Fin 41,
    PrimorialRange.Tools.isPrimeB (887+i.val) = true →
    887+i.val ∈ eligiblePrimes := by decide +kernel

private theorem small_cover : ∀ i j : Fin eligiblePrimes.length,
    eligiblePrimes.get i * eligiblePrimes.get j < 822649 →
    eligiblePrimes.get i * eligiblePrimes.get j ∈ candidates := by decide +kernel

private theorem cover : ∀ i j : Fin 41,
    (PrimorialRange.Tools.isPrimeB (887+i.val) &&
      PrimorialRange.Tools.isPrimeB (887+j.val) &&
      ((887+i.val)*(887+j.val) < 822649)) →
    (887+i.val)*(887+j.val) ∈ candidates :=
  cover_by_prime_list 887 822649 41 candidates eligiblePrimes prime_mem small_cover

private theorem fail_group_0 :
    ([786769, 804509, 808057, 815153] : List ℕ).all (failsFermat Q 1233) = true := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1233) = true := by
  exact fail_group_0

theorem exact_value : OeisA38771.a 153 = 822649 := by
  apply exact_from_finite_cover 153 822649 887 Q 1233 41 candidates
  · rw [PrimorialRange.NextTable.prod_nth 153 (by decide), PrimorialRange.NextTable.Qf_eq 153 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 153 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 907) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 153).IsSemiprime := by
  rw [exact_value, show 822649 = 907*907 by decide]
  exact (by norm_num : Nat.Prime 907).mul_isAlmostPrime_two (by norm_num : Nat.Prime 907)

end PrimorialRange.Index153
