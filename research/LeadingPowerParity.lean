import Mathlib

/-!
# A sufficiently early half-phase visit is an even-denominator convergent

This elementary lemma supports the lower-limit argument in LeadingPowerParity.md.
It uses Mathlib's Legendre theorem and ordinary rational reduction. It does not
formalize the decimal bridge, Ridout's theorem or the asymptotic parity formulas.
-/

namespace LeadingPowerParity

/-- Reducing an odd numerator over `2*k` preserves an even denominator.
A half-phase visit with `8*k*w < 1` is therefore a principal convergent of
even denominator at most `2*k`. -/
theorem early_half_hit_is_even_convergent (α : ℝ) (k : ℕ) (z : ℤ) (w : ℝ)
    (hk : 0 < k) (hhit : |(k : ℝ) * α - z - 1 / 2| ≤ w)
    (hsmall : 8 * (k : ℝ) * w < 1) :
    ∃ r : ℚ, Even r.den ∧ r.den ≤ 2 * k ∧
      (r : ℝ) = ((z : ℝ) + 1 / 2) / k ∧
      ∃ i : ℕ, α.convergent i = r := by
  let r : ℚ := mkRat (2 * z + 1) (2 * k)
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hkz : (2 * (k : ℤ)) ≠ 0 := by omega
  have hrdef : r = Rat.divInt (2 * z + 1) (2 * (k : ℤ)) := rfl
  obtain ⟨d, hnum, hden⟩ := Rat.num_den_mk hkz hrdef
  have hodd : Odd (d * r.num) := by
    rw [← hnum]
    exact ⟨z, by ring⟩
  have hdodd : Odd d := (Int.odd_mul.mp hodd).1
  have hdeven : Even (d * (r.den : ℤ)) := by
    rw [← hden]
    exact ⟨k, by ring⟩
  have hreven : Even r.den := by
    have h := (Int.even_mul.mp hdeven).resolve_left (Int.not_even_iff_odd.mpr hdodd)
    exact_mod_cast h
  have hdivz : (r.den : ℤ) ∣ 2 * (k : ℤ) := by
    rw [hrdef]
    exact Rat.den_dvd _ _
  have hdiv : r.den ∣ 2 * k := by exact_mod_cast hdivz
  have hdenle : r.den ≤ 2 * k := Nat.le_of_dvd (by omega) hdiv
  have hr : (r : ℝ) = ((z : ℝ) + 1 / 2) / k := by
    dsimp only [r]
    rw [Rat.cast_mkRat_of_ne_zero _ (by positivity)]
    push_cast
    field_simp
  have he : |α - (r : ℝ)| = |(k : ℝ) * α - z - 1 / 2| / k := by
    rw [hr]
    calc
      _ = |((k : ℝ) * α - z - 1 / 2) / k| := by
        congr 1
        field_simp
        ring
      _ = _ := by rw [abs_div, abs_of_pos hkr]
  have hw : 0 ≤ w := (abs_nonneg _).trans hhit
  have hdenpos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hdenle' : (r.den : ℝ) ≤ 2 * k := by exact_mod_cast hdenle
  have hsquare : (r.den : ℝ) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 := by
    nlinarith
  have hbound : 2 * w * (r.den : ℝ) ^ 2 < k := by
    have h := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ 2 * w by positivity)
    have hh := mul_lt_mul_of_pos_right hsmall hkr
    nlinarith
  have hleg : |α - (r : ℝ)| < 1 / (2 * (r.den : ℝ) ^ 2) := by
    rw [he]
    apply (div_le_div_of_nonneg_right hhit hkr.le).trans_lt
    apply (div_lt_div_iff₀ hkr (by positivity)).mpr
    nlinarith
  obtain ⟨i, hi⟩ := Real.exists_rat_eq_convergent hleg
  exact ⟨r, hreven, hdenle, hr, i, hi.symm⟩

end LeadingPowerParity
