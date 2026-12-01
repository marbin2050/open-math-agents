import BinaryPalindromeFifthResidues

/-!
Binary palindromes and their fifth powers. The padded leading-prefix bridge
is reused from `BinaryPalindromeCubeBridge`; the fixed-width residue certificate
is provided independently by `BinaryPalindromeFifthResidues`.
-/

namespace BinaryPalindromeFifths

lemma no_minus_one_window {D : ℝ} (hD : 512 ≤ D) (q : Fin 5) :
    ¬ ((2 * D - 2) ^ 5 < (2 * D - 1) * D ^ 4 * 2 ^ q.val ∧
      (2 * D - 2) * D ^ 4 * 2 ^ q.val < (2 * D - 1) ^ 5) := by
  rintro ⟨hlo, hhi⟩
  have h0 : 0 ≤ D := by linarith
  have h2 : 512 * D ≤ D ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) h0]
  have h3 : 512 * D ^ 2 ≤ D ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg D)]
  have h4 : 512 * D ^ 3 ≤ D ^ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (pow_nonneg h0 3)]
  have h5 : 512 * D ^ 4 ≤ D ^ 5 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD) (pow_nonneg h0 4)]
  fin_cases q <;> norm_num at hlo hhi <;>
    nlinarith [sq_nonneg D, pow_nonneg h0 3, pow_nonneg h0 4]

lemma exclude_one_residue {x : ℕ} (hx : 1 < x) (hr : x % 2 ^ 25 = 1)
    (hp : (Nat.digits 2 x).reverse = Nat.digits 2 x) :
    (Nat.digits 2 (x ^ 5)).reverse ≠ Nat.digits 2 (x ^ 5) := by
  have hd25 : 2 ^ 25 ∣ x - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mp
    (by simpa [Nat.ModEq] using hr.symm)
  let k := padicValNat 2 (x - 1)
  have hk : 25 ≤ k := (padicValNat_dvd_iff_le (by omega : x - 1 ≠ 0)).mp hd25
  have hd : 2 ^ k ∣ x - 1 := pow_padicValNat_dvd
  have hnd : ¬ 2 ^ (k + 1) ∣ x - 1 := pow_succ_padicValNat_not_dvd (by omega)
  have hcap : 5 ≤ 2 ^ (k - 2) := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ k - 2 by omega)
    norm_num at hh
    omega
  exact BinaryPalindromeMultiples.not_palindromic_power hx (by omega) hd hnd hp
    (by decide) hcap

lemma fifth_power_minus_one_residue {k : ℕ} (hk : 1 ≤ k) :
    (2 ^ k - 1) ^ 5 % 2 ^ (k + 1) = 2 ^ k - 1 := by
  have hP : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
  have hD : 2 ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 2 ^ k = 2 * a + 2 := by
    refine ⟨2 ^ (k - 1) - 1, ?_⟩
    have : 0 < 2 ^ (k - 1) := by positivity
    omega
  have hR : 2 ^ k - 1 = 2 * a + 1 := by omega
  have hsq : (2 ^ k - 1) ^ 2 = 2 ^ (k + 1) * a + 1 := by
    rw [hR, hP, ha]
    ring
  have hlarge : 1 < 2 ^ (k + 1) := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k + 1 by omega)
    norm_num at hh
    omega
  have hs : (2 ^ k - 1) ^ 2 % 2 ^ (k + 1) = 1 := by
    rw [hsq, Nat.add_mod, Nat.mul_mod]
    simp [Nat.mod_eq_of_lt hlarge]
  calc (2 ^ k - 1) ^ 5 % 2 ^ (k + 1) =
        (((2 ^ k - 1) ^ 2) ^ 2 * (2 ^ k - 1)) % 2 ^ (k + 1) := by congr 1; ring
    _ = (2 ^ k - 1) % 2 ^ (k + 1) := by
      rw [Nat.mul_mod, Nat.pow_mod, hs]
      simp only [one_pow, Nat.mod_eq_of_lt hlarge, one_mul, Nat.mod_mod]
    _ = 2 ^ k - 1 := Nat.mod_eq_of_lt (by rw [hP]; omega)

lemma exclude_minus_one_residue {x : ℕ} (hx : 0 < x)
    (hr : x % 2 ^ 25 = 2 ^ 25 - 1)
    (hp : (Nat.digits 2 x).reverse = Nat.digits 2 x) :
    (Nat.digits 2 (x ^ 5)).reverse ≠ Nat.digits 2 (x ^ 5) := by
  intro h5
  have hlarge : 2 ^ 25 - 1 ≤ x := hr.symm.trans_le (Nat.mod_le x (2 ^ 25))
  have hx3 : 3 < x := by norm_num at hlarge; omega
  have hr512 : x % 512 = 511 := by
    calc x % 512 = (x % 2 ^ 25) % 512 :=
          (Nat.mod_mod_of_dvd x (by norm_num : 512 ∣ 2 ^ 25)).symm
      _ = 511 := by rw [hr]; norm_num
  obtain ⟨k, hk, hrk, _⟩ := BinaryPalindromeCubeBridge.minus_one_deviation hx3 hr512
  have hc : x ^ 5 % 2 ^ (k + 1) = 2 ^ k - 1 := by
    rw [Nat.pow_mod, hrk]
    exact fifth_power_minus_one_residue (by omega)
  obtain ⟨q, hlo, hhi⟩ := BinaryPalindromeFifthResidues.fifth_prefix_inequalities hx
    (show 0 < k + 1 by omega) hp h5
  rw [hrk, hc, Nat.add_sub_cancel,
    BinaryPalindromeCubeWords.word_minus_one k hk] at hlo hhi
  have hD : (512 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (show 512 ≤ 2 ^ k by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  push_cast at hlo hhi
  apply no_minus_one_window hD q
  constructor
  · convert hlo using 1
    ring
  · convert hhi using 1
    ring

/-- The only positive integer whose binary expansion and fifth-power
expansion are both palindromes is one. -/
theorem palindrome_fifth_iff {x : ℕ} (hx : 0 < x) :
    ((Nat.digits 2 x).reverse = Nat.digits 2 x ∧
      (Nat.digits 2 (x ^ 5)).reverse = Nat.digits 2 (x ^ 5)) ↔ x = 1 := by
  constructor
  · rintro ⟨hp, h5⟩
    by_contra hx1
    rcases BinaryPalindromeFifthResidues.fifth_pair_residues hx hp h5 with hr | hr
    · exact exclude_one_residue (by omega) hr hp h5
    · exact exclude_minus_one_residue hx hr hp h5
  · rintro rfl
    decide +kernel

/-- No positive exponent and its quintuple both give binary-palindromic
powers of three. -/
theorem not_palindromes_at_quintuple_exponents {n : ℕ} (hn : 0 < n) :
    ¬ ((Nat.digits 2 (3 ^ n)).reverse = Nat.digits 2 (3 ^ n) ∧
      (Nat.digits 2 (3 ^ (5 * n))).reverse = Nat.digits 2 (3 ^ (5 * n))) := by
  rintro ⟨hp, h5⟩
  have h5' : (Nat.digits 2 ((3 ^ n) ^ 5)).reverse = Nat.digits 2 ((3 ^ n) ^ 5) := by
    simpa [← pow_mul, Nat.mul_comm n 5] using h5
  have hh := (palindrome_fifth_iff (by positivity : 0 < 3 ^ n)).mp ⟨hp, h5'⟩
  have hbig : 3 ≤ 3 ^ n := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ n by omega)
  omega

end BinaryPalindromeFifths
