import BinaryPalindromeMultiples
import BinaryPalindromeCubes
import BinaryPalindromeCubeWords

/-!
Exact digit and normalization bridge for binary palindromes with palindromic
cubes. Finite and polynomial certificates are provided independently by
`BinaryPalindromeCubes`.
-/

namespace BinaryPalindromeCubeBridge

/-- The leading-prefix window remains valid when the chosen width exceeds
the digit length: zero padding gives equality at its lower endpoint. -/
theorem padded_prefix_window {x w : ℕ} (hx : 0 < x) (hw : 0 < w)
    (hp : (Nat.digits 2 x).reverse = Nat.digits 2 x) :
    let v : ℕ := Nat.ofDigits 2 ((Nat.digitsAppend 2 w (x % 2 ^ w)).reverse)
    let y : ℝ := (x : ℝ) / (2 : ℝ) ^ ((Nat.digits 2 x).length - 1)
    (v : ℝ) ≤ y * 2 ^ (w - 1) ∧ y * 2 ^ (w - 1) < v + 1 := by
  dsimp only
  have hL : 0 < (Nat.digits 2 x).length := List.length_pos_iff.mpr
    (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  by_cases hwidth : w ≤ (Nat.digits 2 x).length
  · have hwordlen : (Nat.digitsAppend 2 w (x % 2 ^ w)).length = w :=
      Nat.length_digitsAppend (by decide) w (Nat.mod_lt _ (by positivity))
    have hworddigits : ∀ d ∈ Nat.digitsAppend 2 w (x % 2 ^ w), d < 2 := by
      intro d hd
      exact Nat.lt_of_mem_digitsAppend (by decide) w d hd
    have hwordval : Nat.ofDigits 2 (Nat.digitsAppend 2 w (x % 2 ^ w)) = x % 2 ^ w := by
      simp [Nat.digitsAppend, Nat.ofDigits_append, Nat.ofDigits_digits]
    have hq := BinaryPalindromeMultiples.leading_block_from_suffix hp hwidth
      hwordlen hworddigits hwordval.symm
    have hlo := Nat.div_mul_le_self x (2 ^ ((Nat.digits 2 x).length - w))
    have hhi := Nat.lt_div_mul_add (a := x)
      (show 0 < 2 ^ ((Nat.digits 2 x).length - w) by positivity)
    rw [hq] at hlo hhi
    have hpow : (2 : ℝ) ^ ((Nat.digits 2 x).length - 1) =
        2 ^ ((Nat.digits 2 x).length - w) * 2 ^ (w - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hscale : (x : ℝ) / (2 : ℝ) ^ ((Nat.digits 2 x).length - 1) * 2 ^ (w - 1) =
        (x : ℝ) / 2 ^ ((Nat.digits 2 x).length - w) := by
      rw [hpow]
      field_simp
    rw [hscale]
    constructor
    · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ ((Nat.digits 2 x).length - w))]
      exact_mod_cast hlo
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ ((Nat.digits 2 x).length - w))]
      exact_mod_cast (show x <
        (Nat.ofDigits 2 ((Nat.digitsAppend 2 w (x % 2 ^ w)).reverse) + 1) *
          2 ^ ((Nat.digits 2 x).length - w) by nlinarith [hhi])
  · have hxsmall : x < 2 ^ w := by
      exact (Nat.digits_length_le_iff (by decide) x).mp (by omega)
    rw [Nat.mod_eq_of_lt hxsmall, Nat.digitsAppend, List.reverse_append, hp]
    simp only [List.reverse_replicate, Nat.ofDigits_append, Nat.ofDigits_replicate_zero,
      List.length_replicate, Nat.ofDigits_digits, zero_add]
    have hpow : (2 : ℝ) ^ (w - 1) =
        2 ^ ((Nat.digits 2 x).length - 1) * 2 ^ (w - (Nat.digits 2 x).length) := by
      rw [← pow_add]
      congr 1
      omega
    have heq : (x : ℝ) / (2 : ℝ) ^ ((Nat.digits 2 x).length - 1) * 2 ^ (w - 1) =
        (2 ^ (w - (Nat.digits 2 x).length) * x : ℕ) := by
      rw [hpow]
      push_cast
      field_simp
    rw [heq]
    constructor
    · rfl
    · exact lt_add_one _

/-- Every pair of palindromes (x,x³) passes one of the three normalized
prefix-window tests, at every positive width, including padded widths. -/
theorem cube_prefix_inequalities {x w : ℕ} (hx : 0 < x) (hw : 0 < w)
    (hp : (Nat.digits 2 x).reverse = Nat.digits 2 x)
    (hc : (Nat.digits 2 (x ^ 3)).reverse = Nat.digits 2 (x ^ 3)) :
    let v : ℕ := Nat.ofDigits 2 ((Nat.digitsAppend 2 w (x % 2 ^ w)).reverse)
    let u : ℕ := Nat.ofDigits 2 ((Nat.digitsAppend 2 w (x ^ 3 % 2 ^ w)).reverse)
    ∃ q : Fin 3,
      (v : ℝ) ^ 3 < (u + 1 : ℝ) * ((2 : ℝ) ^ (w - 1)) ^ 2 * 2 ^ q.val ∧
      (u : ℝ) * ((2 : ℝ) ^ (w - 1)) ^ 2 * 2 ^ q.val < (v + 1 : ℝ) ^ 3 := by
  let e := (Nat.digits 2 x).length - 1
  let f := (Nat.digits 2 (x ^ 3)).length - 1
  have hx3 : 0 < x ^ 3 := pow_pos hx _
  have hL : 0 < (Nat.digits 2 x).length := List.length_pos_iff.mpr
    (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have hC : 0 < (Nat.digits 2 (x ^ 3)).length := List.length_pos_iff.mpr
    (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have he : (Nat.digits 2 x).length = e + 1 := by dsimp [e]; omega
  have hf : (Nat.digits 2 (x ^ 3)).length = f + 1 := by dsimp [f]; omega
  have hloX : 2 ^ e ≤ x := (Nat.lt_digits_length_iff (by decide) x).mp (by omega)
  have hhiX : x < 2 ^ (e + 1) := (Nat.digits_length_le_iff (by decide) x).mp (by omega)
  have hloCube : 2 ^ (3 * e) ≤ x ^ 3 := by
    simpa [mul_comm 3 e, pow_mul] using Nat.pow_le_pow_left hloX 3
  have hhiCube : x ^ 3 < 2 ^ (3 * e + 3) := by
    have hh := Nat.pow_lt_pow_left hhiX (by decide : 3 ≠ 0)
    convert hh using 1
    rw [← pow_mul]
    congr 1
    ring
  have hfl : 3 * e ≤ f := by
    have hh := (Nat.lt_digits_length_iff (by decide) (x ^ 3)).mpr hloCube
    omega
  have hfu : f < 3 * e + 3 := by
    have hh := (Nat.digits_length_le_iff (by decide) (x ^ 3)).mpr hhiCube
    omega
  let q : Fin 3 := ⟨f - 3 * e, by omega⟩
  have hfq : f = 3 * e + q.val := by dsimp [q]; omega
  let y : ℝ := (x : ℝ) / (2 : ℝ) ^ e
  let z : ℝ := (x ^ 3 : ℕ) / (2 : ℝ) ^ f
  let D : ℝ := (2 : ℝ) ^ (w - 1)
  let v : ℕ := Nat.ofDigits 2 ((Nat.digitsAppend 2 w (x % 2 ^ w)).reverse)
  let u : ℕ := Nat.ofDigits 2 ((Nat.digitsAppend 2 w (x ^ 3 % 2 ^ w)).reverse)
  have hV : (v : ℝ) ≤ y * D ∧ y * D < v + 1 := padded_prefix_window hx hw hp
  have hU : (u : ℝ) ≤ z * D ∧ z * D < u + 1 := padded_prefix_window hx3 hw hc
  have hpow : (2 : ℝ) ^ f = ((2 : ℝ) ^ e) ^ 3 * 2 ^ q.val := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hrel : y ^ 3 = z * 2 ^ q.val := by
    dsimp only [y, z]
    rw [hpow]
    push_cast
    field_simp
  have hrelD : (y * D) ^ 3 = (z * D) * (D ^ 2 * 2 ^ q.val) := by
    rw [mul_pow, hrel]
    ring
  have hD : 0 < D ^ 2 * 2 ^ q.val := by dsimp [D]; positivity
  refine ⟨q, ?_, ?_⟩
  · calc (v : ℝ) ^ 3 ≤ (y * D) ^ 3 := pow_le_pow_left₀ (by positivity) hV.1 3
      _ = (z * D) * (D ^ 2 * 2 ^ q.val) := hrelD
      _ < (u + 1) * (D ^ 2 * 2 ^ q.val) := mul_lt_mul_of_pos_right hU.2 hD
      _ = (u + 1 : ℝ) * D ^ 2 * 2 ^ q.val := by ring
  · calc (u : ℝ) * D ^ 2 * 2 ^ q.val = u * (D ^ 2 * 2 ^ q.val) := by ring
      _ ≤ (z * D) * (D ^ 2 * 2 ^ q.val) := mul_le_mul_of_nonneg_right hU.1 hD.le
      _ = (y * D) ^ 3 := hrelD.symm
      _ < (v + 1 : ℝ) ^ 3 := pow_lt_pow_left₀ hV.2 (by dsimp [y, D]; positivity) (by decide)

lemma palindrome_is_odd {x : ℕ} (hx : 0 < x)
    (hp : (Nat.digits 2 x).reverse = Nat.digits 2 x) : x % 2 = 1 := by
  have hlast := Nat.getLast_digit_ne_zero 2 (show x ≠ 0 by omega)
  simp only [List.getLast_eq_head_reverse] at hlast
  simp only [hp] at hlast
  simp only [Nat.digits_eq_cons_digits_div (by decide : 1 < 2)
    (show x ≠ 0 by omega), List.head_cons] at hlast
  omega

theorem residue_trichotomy {x : ℕ} (hx : 0 < x)
    (hp : (Nat.digits 2 x).reverse = Nat.digits 2 x)
    (hc : (Nat.digits 2 (x ^ 3)).reverse = Nat.digits 2 (x ^ 3)) :
    x % 512 = 1 ∨ x % 512 = 3 ∨ x % 512 = 511 := by
  obtain ⟨q, hlo, hhi⟩ := cube_prefix_inequalities hx (show 0 < 9 by decide) hp hc
  norm_num only [show (2 : ℕ) ^ 9 = 512 by decide, show (9 : ℕ) - 1 = 8 by decide,
    show (2 : ℝ) ^ 8 = 256 by norm_num] at hlo hhi
  have hcube : x ^ 3 % 512 = (x % 512) ^ 3 % 512 := Nat.pow_mod _ _ _
  change (BinaryPalindromeCubes.reverse9 (x % 512) : ℝ) ^ 3 <
    (BinaryPalindromeCubes.reverse9 (x ^ 3 % 512) + 1 : ℝ) * 65536 * 2 ^ q.val at hlo
  change (BinaryPalindromeCubes.reverse9 (x ^ 3 % 512) : ℝ) * 65536 * 2 ^ q.val <
    (BinaryPalindromeCubes.reverse9 (x % 512) + 1 : ℝ) ^ 3 at hhi
  rw [hcube] at hlo hhi
  have hodd : (x % 512) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 512)]
    exact palindrome_is_odd hx hp
  have hh := BinaryPalindromeCubes.necessary_odd_residue (x % 512) q.val
    (Nat.mod_lt _ (by decide)) q.isLt hodd
    (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  tauto

lemma exclude_one_residue {x : ℕ} (hx : 1 < x) (hr : x % 512 = 1)
    (hp : (Nat.digits 2 x).reverse = Nat.digits 2 x) :
    (Nat.digits 2 (x ^ 3)).reverse ≠ Nat.digits 2 (x ^ 3) := by
  have hd9 : 2 ^ 9 ∣ x - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mp
    (by simpa [Nat.ModEq] using hr.symm)
  let k := padicValNat 2 (x - 1)
  have hk : 9 ≤ k := (padicValNat_dvd_iff_le (by omega : x - 1 ≠ 0)).mp hd9
  have hd : 2 ^ k ∣ x - 1 := pow_padicValNat_dvd
  have hnd : ¬ 2 ^ (k + 1) ∣ x - 1 := pow_succ_padicValNat_not_dvd (by omega)
  have hcap : 3 ≤ 2 ^ (k - 2) := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ k - 2 by omega)
    norm_num at hh
    omega
  exact BinaryPalindromeMultiples.not_palindromic_power hx (by omega) hd hnd hp
    (by decide) hcap

lemma exclude_three_window {x k : ℕ} (hx : 0 < x) (hk : 9 ≤ k)
    (hr : x % 2 ^ (k + 1) = 2 ^ k + 3)
    (hcube : x ^ 3 % 2 ^ (k + 1) = 2 ^ k + 27)
    (hp : (Nat.digits 2 x).reverse = Nat.digits 2 x) :
    (Nat.digits 2 (x ^ 3)).reverse ≠ Nat.digits 2 (x ^ 3) := by
  intro hc
  obtain ⟨q, hlo, hhi⟩ := cube_prefix_inequalities hx (show 0 < k + 1 by omega) hp hc
  rw [hr, hcube, Nat.add_sub_cancel,
    BinaryPalindromeCubeWords.word_three k hk,
    BinaryPalindromeCubeWords.word_twenty_seven k hk] at hlo hhi
  have hD : (512 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (show 512 ≤ 2 ^ k by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  push_cast at hlo hhi
  apply BinaryPalindromeCubes.no_three_deviation_window hD q
  constructor
  · convert hlo using 1
    ring
  · convert hhi using 1
    ring

lemma exclude_minus_one_window {x k : ℕ} (hx : 0 < x) (hk : 9 ≤ k)
    (hr : x % 2 ^ (k + 1) = 2 ^ k - 1)
    (hcube : x ^ 3 % 2 ^ (k + 1) = 2 ^ k - 1)
    (hp : (Nat.digits 2 x).reverse = Nat.digits 2 x) :
    (Nat.digits 2 (x ^ 3)).reverse ≠ Nat.digits 2 (x ^ 3) := by
  intro hc
  obtain ⟨q, hlo, hhi⟩ := cube_prefix_inequalities hx (show 0 < k + 1 by omega) hp hc
  rw [hr, hcube, Nat.add_sub_cancel,
    BinaryPalindromeCubeWords.word_minus_one k hk] at hlo hhi
  have hD : (512 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (show 512 ≤ 2 ^ k by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  push_cast at hlo hhi
  apply BinaryPalindromeCubes.no_minus_one_deviation_window hD q
  constructor
  · convert hlo using 1
    ring
  · convert hhi using 1
    ring

private lemma deviation_factor {a : ℕ} (ha : a ≠ 0) (hd : 512 ∣ a) :
    ∃ k t : ℕ, 9 ≤ k ∧ Odd t ∧ a = 2 ^ k * t := by
  obtain ⟨k, t, ht, he⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have hc : Nat.Coprime (2 ^ 9) t := ht.coprime_two_left.pow_left 9
  have hp : 2 ^ 9 ∣ 2 ^ k := hc.dvd_mul_right.mp (by simpa [← he] using hd)
  exact ⟨k, t, (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hp, ht, he⟩

theorem three_deviation {x : ℕ} (hx : 3 < x) (hr : x % 512 = 3) :
    ∃ k : ℕ, 9 ≤ k ∧ x % 2 ^ (k + 1) = 2 ^ k + 3 ∧
      x ^ 3 % 2 ^ (k + 1) = 2 ^ k + 27 := by
  obtain ⟨k, t, hk, ht, he⟩ := deviation_factor (show x - 3 ≠ 0 by omega)
    (Nat.dvd_of_mod_eq_zero (show (x - 3) % 512 = 0 by omega))
  have hp : 512 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hform : x = 3 + 2 ^ k * t := by omega
  have hP : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
  have hD : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  obtain ⟨u, hu⟩ := ht
  have hxeq : x = 2 ^ (k + 1) * u + (2 ^ k + 3) := by
    rw [hform, hu, hP]
    ring
  have hm : x % 2 ^ (k + 1) = 2 ^ k + 3 := by
    rw [hxeq, Nat.add_mod, Nat.mul_mod]
    simp [Nat.mod_eq_of_lt (show 2 ^ k + 3 < 2 ^ (k + 1) by omega)]
  refine ⟨k, hk, hm, ?_⟩
  have hc : (2 ^ k + 3) ^ 3 =
      2 ^ (k + 1) * (2 * (2 ^ (k - 1)) ^ 2 + 9 * 2 ^ (k - 1) + 13) +
        (2 ^ k + 27) := by
    rw [hP, hD]
    ring
  rw [Nat.pow_mod, hm, hc, Nat.add_mod, Nat.mul_mod]
  simp [Nat.mod_eq_of_lt (show 2 ^ k + 27 < 2 ^ (k + 1) by omega)]

theorem minus_one_deviation {x : ℕ} (hx : 3 < x) (hr : x % 512 = 511) :
    ∃ k : ℕ, 9 ≤ k ∧ x % 2 ^ (k + 1) = 2 ^ k - 1 ∧
      x ^ 3 % 2 ^ (k + 1) = 2 ^ k - 1 := by
  obtain ⟨k, t, hk, ht, he⟩ := deviation_factor
    (ne_of_gt (lt_trans (by decide : 0 < 3) (hx.trans (Nat.lt_succ_self x))))
    (Nat.dvd_of_mod_eq_zero (show (x + 1) % 512 = 0 by omega))
  have hp : 512 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hP : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
  have hD : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  obtain ⟨u, hu⟩ := ht
  have hprod : 2 ^ k * t = 2 ^ (k + 1) * u + 2 ^ k := by
    rw [hu, hP]
    ring
  rw [hprod] at he
  have hxeq : x = 2 ^ (k + 1) * u + (2 ^ k - 1) := by omega
  have hm : x % 2 ^ (k + 1) = 2 ^ k - 1 := by
    rw [hxeq, Nat.add_mod, Nat.mul_mod]
    simp [Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ (k + 1) by omega)]
  refine ⟨k, hk, hm, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 2 ^ k = 2 * a + 2 := by
    refine ⟨2 ^ (k - 1) - 1, ?_⟩
    have : 0 < 2 ^ (k - 1) := by positivity
    omega
  have hR : 2 ^ k - 1 = 2 * a + 1 := by omega
  have hc : (2 ^ k - 1) ^ 3 =
      2 ^ (k + 1) * ((2 ^ k - 1) * a) + (2 ^ k - 1) := by
    rw [hR, hP, ha]
    ring
  rw [Nat.pow_mod, hm, hc, Nat.add_mod, Nat.mul_mod]
  simp [Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ (k + 1) by omega)]

/-- The positive integers whose binary expansions and cubed expansions are
both palindromic are exactly 1 and 3. -/
theorem palindrome_cube_iff {x : ℕ} (hx : 0 < x) :
    ((Nat.digits 2 x).reverse = Nat.digits 2 x ∧
      (Nat.digits 2 (x ^ 3)).reverse = Nat.digits 2 (x ^ 3)) ↔ x = 1 ∨ x = 3 := by
  constructor
  · rintro ⟨hp, hc⟩
    by_cases hsmall : x < 256
    · have hh := (BinaryPalindromeCubes.small_cube_palindromes ⟨x, hsmall⟩).mp ⟨hp, hc⟩
      dsimp only at hh
      omega
    · have hx3 : 3 < x := by omega
      rcases residue_trichotomy hx hp hc with hr | hr | hr
      · exact (exclude_one_residue (by omega) hr hp hc).elim
      · obtain ⟨k, hk, hr, hrc⟩ := three_deviation hx3 hr
        exact (exclude_three_window hx hk hr hrc hp hc).elim
      · obtain ⟨k, hk, hr, hrc⟩ := minus_one_deviation hx3 hr
        exact (exclude_minus_one_window hx hk hr hrc hp hc).elim
  · rintro (rfl | rfl) <;> decide +kernel

/-- Powers of three at exponents n and 3n cannot both be binary palindromes
once n is at least two. -/
theorem not_palindromes_at_triple_exponents {n : ℕ} (hn : 2 ≤ n) :
    ¬ ((Nat.digits 2 (3 ^ n)).reverse = Nat.digits 2 (3 ^ n) ∧
      (Nat.digits 2 (3 ^ (3 * n))).reverse = Nat.digits 2 (3 ^ (3 * n))) := by
  rintro ⟨hp, hc⟩
  have hc' : (Nat.digits 2 ((3 ^ n) ^ 3)).reverse = Nat.digits 2 ((3 ^ n) ^ 3) := by
    simpa [← pow_mul, Nat.mul_comm n 3] using hc
  have hh := (palindrome_cube_iff (by positivity : 0 < 3 ^ n)).mp ⟨hp, hc'⟩
  have hbig : 9 ≤ 3 ^ n := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hn
  omega

end BinaryPalindromeCubeBridge
