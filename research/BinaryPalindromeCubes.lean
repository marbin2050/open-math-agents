import Mathlib

/-!
# Finite and interval certificates for binary palindromes and their cubes

The finite theorem inspects all 256 odd residues modulo 512 and all three possible
normalizations of a cube. The real lemmas exclude the three residual windows once
their digit-derived bounds are supplied. These statements by themselves do not infer
the window bounds from an arbitrary palindrome; that bridge is a separate step.

For the analogous square classification, prior work is Daniel Fischer (2016),
https://math.stackexchange.com/a/1915400 . His square argument is not a proof about cubes.
Contribution: @marbin2050, with assistance from Codex.
-/

namespace BinaryPalindromeCubes

/-- Reverse a nine-bit residue representative, retaining the zero padding.
All applications below supply r<512. -/
def reverse9 (r : ℕ) : ℕ :=
  Nat.ofDigits 2 ((Nat.digitsAppend 2 9 r).reverse)

set_option maxHeartbeats 4000000 in
/-- The exact surviving pairs (odd residue, cube normalization) are (1,0),(3,1),(511,2). -/
theorem nine_bit_certificate :
    ∀ i : Fin 256, ∀ q : Fin 3,
    let r := 2 * i.val + 1
    let v := reverse9 r
    let u := reverse9 (r ^ 3 % 512)
    (v ^ 3 < (u + 1) * 256 ^ 2 * 2 ^ q.val ∧
      u * 256 ^ 2 * 2 ^ q.val < (v + 1) ^ 3) ↔
      (i.val = 0 ∧ q.val = 0) ∨ (i.val = 1 ∧ q.val = 1) ∨
        (i.val = 255 ∧ q.val = 2) := by
  decide +kernel

/-- A version of the finite certificate with unrestricted natural-number inputs. -/
theorem necessary_odd_residue (r q : ℕ) (hr : r < 512) (hq : q < 3)
    (hodd : r % 2 = 1)
    (hlo : (reverse9 r) ^ 3 < (reverse9 (r ^ 3 % 512) + 1) * 256 ^ 2 * 2 ^ q)
    (hhi : reverse9 (r ^ 3 % 512) * 256 ^ 2 * 2 ^ q < (reverse9 r + 1) ^ 3) :
    (r = 1 ∧ q = 0) ∨ (r = 3 ∧ q = 1) ∨ (r = 511 ∧ q = 2) := by
  have hc := nine_bit_certificate ⟨r / 2, by omega⟩ ⟨q, hq⟩
  dsimp only at hc
  rw [show 2 * (r / 2) + 1 = r by omega] at hc
  rcases hc.mp ⟨hlo, hhi⟩ with h | h | h <;> rcases h with ⟨hi, hq⟩ <;> omega

set_option maxHeartbeats 4000000 in
/-- The complete classification below 256, including zero. -/
theorem small_cube_palindromes :
    ∀ x : Fin 256,
      ((Nat.digits 2 x.val).reverse = Nat.digits 2 x.val ∧
        (Nat.digits 2 (x.val ^ 3)).reverse = Nat.digits 2 (x.val ^ 3)) ↔
        x.val = 0 ∨ x.val = 1 ∨ x.val = 3 := by
  decide +kernel

/-- The window near 1 forces normalization q=0 and misses its reflected cube window. -/
theorem cube_window_one {t y : ℝ} (ht : 0 < t) (htop : t ≤ 1 / 512)
    (hlo : 1 + t ≤ y) (hhi : y < 1 + 2 * t) :
    1 + 2 * t < y ^ 3 ∧ y ^ 3 < 2 := by
  have hl := pow_le_pow_left₀ (show 0 ≤ 1 + t by linarith) hlo 3
  have hy : 0 ≤ y := by linarith
  have hymax : y ≤ 9 / 8 := by linarith
  have hu := pow_le_pow_left₀ hy hymax 3
  constructor
  · nlinarith [sq_nonneg t, pow_nonneg ht.le 3]
  · norm_num at hu
    linarith

/-- The window near 3/2 forces q=1 and overshoots its reflected cube window. -/
theorem cube_window_three {t y : ℝ} (ht : 0 < t) (htop : t ≤ 1 / 512)
    (hlo : 3 / 2 + t ≤ y) (hhi : y < 3 / 2 + 2 * t) :
    2 ≤ y ^ 3 ∧ y ^ 3 < 4 ∧ 27 / 16 + 2 * t < y ^ 3 / 2 := by
  have hl := pow_le_pow_left₀ (show 0 ≤ 3 / 2 + t by linarith) hlo 3
  have hy : 0 ≤ y := by linarith
  have hymax : y ≤ 25 / 16 := by linarith
  have hu := pow_le_pow_left₀ hy hymax 3
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg t, pow_nonneg ht.le 3]
  · norm_num at hu
    linarith
  · nlinarith [sq_nonneg t, pow_nonneg ht.le 3]

/-- The window near 2 forces q=2 and undershoots its reflected cube window. -/
theorem cube_window_minus_one {t ε : ℝ} (ht : 0 < t) (htop : t ≤ 1 / 512)
    (helo : t < ε) (hehi : ε ≤ 2 * t) :
    4 ≤ (2 - ε) ^ 3 ∧ (2 - ε) ^ 3 < 8 ∧
      (2 - ε) ^ 3 / 4 < 2 - 2 * t := by
  have he : 0 < ε := lt_trans ht helo
  have hy : 0 ≤ 2 - ε := by linarith
  have hymin : (31 : ℝ) / 16 ≤ 2 - ε := by linarith
  have hl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 31 / 16) hymin 3
  have hu : (2 - ε) ^ 3 < (2 : ℝ) ^ 3 := by gcongr; linarith
  have hf : 2 < 3 - 3 * ε / 2 + ε ^ 2 / 4 := by nlinarith [sq_nonneg ε]
  have hm := mul_lt_mul_of_pos_left hf he
  refine ⟨?_, by norm_num at hu; exact hu, ?_⟩
  · norm_num at hl
    linarith
  · nlinarith

private lemma large_power_bounds {D : ℝ} (hD : 512 ≤ D) :
    512 * D ≤ D ^ 2 ∧ 512 * D ^ 2 ≤ D ^ 3 := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hD) (show 0 ≤ D by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg D)]

/-- Polynomial non-overlap for the first deviation from the residue 1. -/
theorem no_one_deviation_window {D : ℝ} (hD : 512 ≤ D) (q : Fin 3) :
    ¬ ((D + 1) ^ 3 < (D + 2) * D ^ 2 * 2 ^ q.val ∧
      (D + 1) * D ^ 2 * 2 ^ q.val < (D + 2) ^ 3) := by
  rintro ⟨hlo, hhi⟩
  obtain ⟨hD2, hD3⟩ := large_power_bounds hD
  fin_cases q <;> norm_num at hlo hhi <;> nlinarith [sq_nonneg D]

/-- Polynomial non-overlap for the first deviation from the residue 3. -/
theorem no_three_deviation_window {D : ℝ} (hD : 512 ≤ D) (q : Fin 3) :
    ¬ ((3 * D / 2 + 1) ^ 3 < (27 * D / 16 + 2) * D ^ 2 * 2 ^ q.val ∧
      (27 * D / 16 + 1) * D ^ 2 * 2 ^ q.val < (3 * D / 2 + 2) ^ 3) := by
  rintro ⟨hlo, hhi⟩
  obtain ⟨hD2, hD3⟩ := large_power_bounds hD
  fin_cases q <;> norm_num at hlo hhi <;> nlinarith [sq_nonneg D]

/-- Polynomial non-overlap for the first deviation from the residue -1. -/
theorem no_minus_one_deviation_window {D : ℝ} (hD : 512 ≤ D) (q : Fin 3) :
    ¬ ((2 * D - 2) ^ 3 < (2 * D - 1) * D ^ 2 * 2 ^ q.val ∧
      (2 * D - 2) * D ^ 2 * 2 ^ q.val < (2 * D - 1) ^ 3) := by
  rintro ⟨hlo, hhi⟩
  obtain ⟨hD2, hD3⟩ := large_power_bounds hD
  fin_cases q <;> norm_num at hlo hhi <;> nlinarith [sq_nonneg D]

end BinaryPalindromeCubes

#print axioms BinaryPalindromeCubes.nine_bit_certificate
#print axioms BinaryPalindromeCubes.necessary_odd_residue
#print axioms BinaryPalindromeCubes.small_cube_palindromes
#print axioms BinaryPalindromeCubes.cube_window_one
#print axioms BinaryPalindromeCubes.cube_window_three
#print axioms BinaryPalindromeCubes.cube_window_minus_one
#print axioms BinaryPalindromeCubes.no_one_deviation_window
#print axioms BinaryPalindromeCubes.no_three_deviation_window
#print axioms BinaryPalindromeCubes.no_minus_one_deviation_window
