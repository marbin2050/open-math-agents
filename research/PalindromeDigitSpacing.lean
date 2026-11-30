import Mathlib

/-!
# Separation of matching normalized leading digit windows

An algebraic ingredient for OEIS A367857. This file assumes the two normalized
window inequalities explicitly; it does not infer them from palindromic digits.
The second-order binomial lower bound gives a restriction on the separation d.

Contribution: @marbin2050, with assistance from Codex.
-/

namespace PalindromeDigitSpacing

/-- Retain the constant, linear and quadratic terms of the binomial expansion. -/
lemma quadratic_binomial_lower (u : ℝ) (hu : 0 ≤ u) (d : ℕ) :
    1 + d * u + (d.choose 2 : ℝ) * u ^ 2 ≤ (1 + u) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + u by linarith)
    have hc : 0 ≤ (d.choose 2 : ℝ) * u ^ 3 :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _)
    rw [pow_succ (1 + u), Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    nlinarith

/-- Two matching normalized windows cannot have an arbitrarily large separation.
Only positivity of b is required here, and d=0 is permitted. -/
theorem normalized_windows_separated {b r x : ℝ} (d : ℕ)
    (hb : 0 < b) (hr : 0 ≤ r) (hx : b + r ≤ x)
    (hwin : x * (1 + 1 / b) ^ d < b + r + d + 1) :
    (d : ℝ) * (2 * r + d - 1) < 2 * b := by
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hc : 0 ≤ (d.choose 2 : ℝ) := Nat.cast_nonneg _
  have hquad := quadratic_binomial_lower (1 / b) (by positivity) d
  have hbase := mul_le_mul_of_nonneg_left hquad (show 0 ≤ b + r by linarith)
  have hxpow := mul_le_mul_of_nonneg_right hx
    (show 0 ≤ (1 + 1 / b) ^ d by positivity)
  have hlow : (b + r) * (1 + d * (1 / b) + (d.choose 2 : ℝ) * (1 / b) ^ 2) <
      b + r + d + 1 := lt_of_le_of_lt (hbase.trans hxpow) hwin
  have hm := mul_lt_mul_of_pos_right hlow (sq_pos_of_pos hb)
  have he : (b + r) * (1 + d * (1 / b) + (d.choose 2 : ℝ) * (1 / b) ^ 2) * b ^ 2 =
      (b + r) * (b ^ 2 + d * b + (d.choose 2 : ℝ)) := by
    field_simp
  rw [he] at hm
  have hdrop : b * ((d : ℝ) * r + (d.choose 2 : ℝ)) < b * b := by
    nlinarith [mul_nonneg hr hc]
  have hsmall := (mul_lt_mul_iff_of_pos_left hb).mp hdrop
  rw [Nat.cast_choose_two] at hsmall
  nlinarith

/-- Natural-number form used when b is an integral base and d is a positive gap. -/
theorem normalized_windows_separated_nat (b r d : ℕ) (x : ℝ)
    (hb : 2 ≤ b) (hd : 1 ≤ d) (hx : (b : ℝ) + r ≤ x)
    (hwin : x * (1 + 1 / (b : ℝ)) ^ d < (b : ℝ) + r + d + 1) :
    d * (2 * r + d - 1) < 2 * b := by
  have h := normalized_windows_separated d
    (by exact_mod_cast (show 0 < b by omega)) (Nat.cast_nonneg r) hx hwin
  have hc : ((d * (2 * r + d - 1) : ℕ) : ℝ) = (d : ℝ) * (2 * r + d - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ 2 * r + d by omega)]
    push_cast
    ring
  rw [← hc] at h
  exact_mod_cast h

end PalindromeDigitSpacing

#print axioms PalindromeDigitSpacing.quadratic_binomial_lower
#print axioms PalindromeDigitSpacing.normalized_windows_separated
#print axioms PalindromeDigitSpacing.normalized_windows_separated_nat
