import PrimorialRangeNextTable
import PrimorialRangeIndex145Cert11

/-! Kernel-replayed ECPP certificate and finite minimum for one A038771 index.
The shared verifier's attribution is retained in PrimorialRangeVerifier.
The finite-cover method is adapted from speech115's pinned index134 proof.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange.Index145

private abbrev Q : ℕ := 142362238228530100452472381012661049227615306041135602384311390729360372764398484807850162334772744087639904828171073665317251138229836528744776306701510012867123622953617400216516063525928797867671746561075462131223619055896753987425733020493817354699720874919856024320172639141643003249457566363448724516405175975846007180969981634156237646125410

private def candidates : List ℕ := [703921, 715667, 719023, 720701, 724057]

private theorem cover : ∀ i j : Fin 29,
    (PrimorialRange.Tools.isPrimeB (839+i.val) &&
      PrimorialRange.Tools.isPrimeB (839+j.val) &&
      ((839+i.val)*(839+j.val) < 727609)) →
    (839+i.val)*(839+j.val) ∈ candidates := by decide +kernel

private theorem all_fail : candidates.all (failsFermat Q 1155) = true := by decide +kernel

theorem exact_value : OeisA38771.a 145 = 727609 := by
  apply exact_from_finite_cover 145 727609 839 Q 1155 29 candidates
  · rw [PrimorialRange.NextTable.prod_nth 145 (by decide), PrimorialRange.NextTable.Qf_eq 145 (by decide)]
    decide +kernel
  · rw [PrimorialRange.NextTable.nth_P 145 (by decide)]
    decide +kernel
  · decide
  · exact Nat.not_prime_of_dvd_of_lt (m := 853) (by decide) (by decide) (by decide)
  · exact ecpp_0
  · decide
  · decide
  · exact cover
  · exact all_fail

theorem semiprime : (OeisA38771.a 145).IsSemiprime := by
  rw [exact_value, show 727609 = 853*853 by decide]
  exact (by norm_num : Nat.Prime 853).mul_isAlmostPrime_two (by norm_num : Nat.Prime 853)

end PrimorialRange.Index145
