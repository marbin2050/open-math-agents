import RecurrenceTwo
import RecurrenceFactorial

/-!
Connecting the integral factorial coefficients to the centered-product
valuation argument for the actual upstream A056921 sequence.
-/

namespace RecurrenceTwoComplete

lemma descending_centered {r i : ℕ} (hi : i < r) :
    ((r + i).descFactorial (2 * i + 1) : ℤ) =
      (r : ℤ) * RecurrenceTwo.centeredProduct r i := by
  induction i generalizing r with
  | zero => simp [RecurrenceTwo.centeredProduct]
  | succ i ih =>
    have hsub : 2 * i + 1 ≤ r + i := by omega
    have hprod : RecurrenceTwo.centeredProduct r (i + 1) =
        RecurrenceTwo.centeredProduct r i * ((r : ℤ) ^ 2 - ((i + 1 : ℕ) : ℤ) ^ 2) := by
      simp only [RecurrenceTwo.centeredProduct, Finset.prod_range_succ]
    rw [hprod, show r + (i + 1) = r + i + 1 by omega,
      show 2 * (i + 1) + 1 = (2 * i + 1) + 1 + 1 by omega,
      Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    push_cast [Nat.cast_sub hsub]
    rw [ih (by omega : i < r)]
    ring

lemma choose_factorial_square {r i : ℕ} (hi : i < r) :
    ((2 * i + 1).factorial : ℤ) *
        ((((r + i).choose (2 * i + 1)) ^ 2 * (2 * i + 1).factorial : ℕ) : ℤ) =
      ((r : ℤ) * RecurrenceTwo.centeredProduct r i) ^ 2 := by
  have hz := congrArg (fun z : ℕ => (z : ℤ))
    (Nat.descFactorial_eq_factorial_mul_choose (r + i) (2 * i + 1))
  push_cast at hz
  rw [descending_centered hi] at hz
  calc
    ((2 * i + 1).factorial : ℤ) *
        ((((r + i).choose (2 * i + 1)) ^ 2 * (2 * i + 1).factorial : ℕ) : ℤ) =
        (((2 * i + 1).factorial : ℤ) * ((r + i).choose (2 * i + 1) : ℤ)) ^ 2 := by
      push_cast
      ring
    _ = ((r : ℤ) * RecurrenceTwo.centeredProduct r i) ^ 2 := by rw [← hz]

lemma coeff_reindex {r i : ℕ} (hi : i < r) :
    RecurrenceFactorial.coeff (2 * r - 1) (r - 1 - i) =
      ((r + i).choose (2 * i + 1)) ^ 2 * (2 * i + 1).factorial := by
  unfold RecurrenceFactorial.coeff
  rw [show 2 * r - 1 - (r - 1 - i) = r + i by omega,
    show 2 * r - 1 - 2 * (r - 1 - i) = 2 * i + 1 by omega,
    show r - 1 - i = (r + i) - (2 * i + 1) by omega,
    Nat.choose_symm (show 2 * i + 1 ≤ r + i by omega)]

lemma coefficient_identity {r i : ℕ} (hi : i < r) :
    ((2 * i + 1).factorial : ℤ) *
        (RecurrenceFactorial.coeff (2 * r - 1) (r - 1 - i) : ℤ) =
      ((r : ℤ) * RecurrenceTwo.centeredProduct r i) ^ 2 := by
  rw [coeff_reindex hi]
  exact choose_factorial_square hi

/-- The unconditional valuation formula for the actual upstream sequence. -/
theorem valuation (j : ℕ) :
    padicValNat 2 (OMA.S_oeis_a056921.a (8 * j + 3)) =
      1 + 2 * padicValNat 2 (j + 1) := by
  let r := 2 * (j + 1)
  let c : ℕ → ℤ := fun i => RecurrenceFactorial.coeff (2 * r - 1) (r - 1 - i)
  refine RecurrenceTwo.actual_valuation_of_factorial_expansion j c ?_ ?_ ?_ ?_
  · have h := coefficient_identity (r := r) (i := 0) (by dsimp [r]; omega)
    simpa [c, r, RecurrenceTwo.centeredProduct] using h
  · have h := coefficient_identity (r := r) (i := 1) (by dsimp [r]; omega)
    simpa [c, r, RecurrenceTwo.centeredProduct, Nat.factorial_succ] using h
  · intro i hi _
    have h := coefficient_identity (r := r) (i := i) (Finset.mem_range.mp hi)
    simpa [c, r] using h
  · simpa [c, r] using RecurrenceFactorial.reindexed_a_expansion j

end RecurrenceTwoComplete
