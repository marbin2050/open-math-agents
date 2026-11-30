import Mathlib

/-!
Dilation obstructions for binary palindromes. Related prior formal work on
additive spacing of palindromic powers of three is recorded in A367857 board
note #679581 (er3s56); this file concerns multiplicative exponent shifts.
-/

namespace BinaryPalindromeMultiples

lemma normalized_power_bounds {D y : ℝ} {m : ℕ} (hD : 0 < D) (hm : 2 ≤ m)
    (hcap : (m : ℝ) ≤ D / 4) (hlo : 1 + 1 / D ≤ y) (hhi : y < 1 + 2 / D) :
    1 + 2 / D < y ^ m ∧ y ^ m < 2 := by
  have hi : 0 < 1 / D := by positivity
  have hy : 1 ≤ y := by linarith
  have hs : 1 + 2 / D < y ^ 2 := by
    have hh : (1 + 1 / D) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    rw [show 2 / D = 2 * (1 / D) by ring]
    nlinarith [sq_pos_of_pos hi]
  have hsmall : y ^ m < 2 := by
    calc y ^ m ≤ (Real.exp (2 / D)) ^ m :=
          pow_le_pow_left₀ (by linarith) (hhi.le.trans (by
            simpa [add_comm] using Real.add_one_le_exp (2 / D))) m
      _ = Real.exp ((m : ℝ) * (2 / D)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by
        have hmc := (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hcap
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hD).mpr
        nlinarith)
      _ < 2 := (Real.exp_lt_two_add_div_two_sub (x := 1 / 2)
        (by norm_num) (by norm_num)).trans (by norm_num)
  exact ⟨hs.trans_le (pow_le_pow_right₀ hy hm), hsmall⟩

lemma leading_block_of_palindrome {N r : ℕ}
    (hp : (Nat.digits 2 N).reverse = Nat.digits 2 N) :
    N / 2 ^ ((Nat.digits 2 N).length - r) =
      Nat.ofDigits 2 (((Nat.digits 2 N).take r).reverse) := by
  rw [Nat.self_div_pow_eq_ofDigits_drop _ N (by decide), List.reverse_take, hp]

/-- The entire leading block is determined by a low block of equal length. -/
lemma leading_block_from_suffix {N r : ℕ} {w : List ℕ}
    (hp : (Nat.digits 2 N).reverse = Nat.digits 2 N)
    (hr : r ≤ (Nat.digits 2 N).length) (hw : w.length = r)
    (hd : ∀ d ∈ w, d < 2) (hmod : N % 2 ^ r = Nat.ofDigits 2 w) :
    N / 2 ^ ((Nat.digits 2 N).length - r) = Nat.ofDigits 2 w.reverse := by
  have ht : (Nat.digits 2 N).take r = w := by
    apply Nat.ofDigits_inj_of_len_eq (b := 2)
      (L1 := (Nat.digits 2 N).take r) (L2 := w) (by decide)
    · simp [List.length_take, Nat.min_eq_left hr, hw]
    · intro d hd'
      exact Nat.digits_lt_base (by decide) (List.mem_of_mem_take hd')
    · exact hd
    · rw [← Nat.self_mod_pow_eq_ofDigits_take r N (by decide)]
      exact hmod
  rw [leading_block_of_palindrome hp, ht]

lemma one_zero_word {k : ℕ} :
    Nat.ofDigits 2 ((1 :: List.replicate (k - 1) 0).reverse) = 2 ^ (k - 1) := by
  rw [Nat.ofDigits_reverse_cons]
  simp

lemma one_zero_one_word {k : ℕ} (hk : 1 ≤ k) :
    Nat.ofDigits 2 ((1 :: (List.replicate (k - 1) 0 ++ [1])).reverse) =
      1 + 2 ^ k := by
  rw [Nat.ofDigits_reverse_cons]
  simp [Nat.ofDigits_cons]
  rw [show k - 1 + 1 = k by omega]

lemma leading_zeros_quotient {N k : ℕ} (hk : 1 ≤ k)
    (hlen : k ≤ (Nat.digits 2 N).length)
    (hp : (Nat.digits 2 N).reverse = Nat.digits 2 N) (hmod : N % 2 ^ k = 1) :
    N / 2 ^ ((Nat.digits 2 N).length - k) = 2 ^ (k - 1) := by
  have hw : (1 :: List.replicate (k - 1) 0).length = k := by simp; omega
  have hd : ∀ d ∈ (1 :: List.replicate (k - 1) 0), d < 2 := by
    intro d hd
    simp only [List.mem_cons, List.mem_replicate] at hd
    rcases hd with rfl | ⟨_, rfl⟩ <;> decide
  have hh := leading_block_from_suffix hp hlen hw hd (by
    simpa [Nat.ofDigits_cons] using hmod)
  simpa only [one_zero_word] using hh

lemma leading_one_zero_one_quotient {N k : ℕ} (hk : 1 ≤ k)
    (hlen : k + 1 ≤ (Nat.digits 2 N).length)
    (hp : (Nat.digits 2 N).reverse = Nat.digits 2 N)
    (hmod : N % 2 ^ (k + 1) = 1 + 2 ^ k) :
    N / 2 ^ ((Nat.digits 2 N).length - (k + 1)) = 1 + 2 ^ k := by
  have hw : (1 :: (List.replicate (k - 1) 0 ++ [1])).length = k + 1 := by simp; omega
  have hd : ∀ d ∈ (1 :: (List.replicate (k - 1) 0 ++ [1])), d < 2 := by
    intro d hd
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hd
    rcases hd with rfl | (⟨_, rfl⟩ | (rfl | hfalse))
    · decide
    · decide
    · decide
    · simp at hfalse
  have hval : Nat.ofDigits 2 (1 :: (List.replicate (k - 1) 0 ++ [1])) = 1 + 2 ^ k := by
    simp [Nat.ofDigits_cons, Nat.ofDigits_append]
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hh := leading_block_from_suffix hp hlen hw hd (by rw [hval]; exact hmod)
  simpa only [one_zero_one_word hk] using hh

theorem normalized_upper {N e k : ℕ} (hk : 1 ≤ k) (hke : k ≤ e + 1)
    (hlen : (Nat.digits 2 N).length = e + 1)
    (hp : (Nat.digits 2 N).reverse = Nat.digits 2 N) (hmod : N % 2 ^ k = 1) :
    (N : ℝ) / (2 : ℝ) ^ e < 1 + 2 / (2 : ℝ) ^ k := by
  have hq := leading_zeros_quotient hk (by omega) hp hmod
  rw [hlen] at hq
  have hbound := Nat.lt_div_mul_add (a := N) (show 0 < 2 ^ (e + 1 - k) by positivity)
  rw [hq] at hbound
  have hpow : (2 : ℝ) ^ e = 2 ^ (k - 1) * 2 ^ (e + 1 - k) := by
    rw [← pow_add]
    congr 1
    omega
  have hkp : (2 : ℝ) ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ e)]
  have heq : (1 + 2 / (2 : ℝ) ^ k) * 2 ^ e =
      2 ^ (k - 1) * 2 ^ (e + 1 - k) + 2 ^ (e + 1 - k) := by
    rw [hpow, hkp]
    field_simp
  rw [heq]
  exact_mod_cast hbound

theorem normalized_lower {N e k : ℕ} (hk : 1 ≤ k) (hke : k ≤ e)
    (hlen : (Nat.digits 2 N).length = e + 1)
    (hp : (Nat.digits 2 N).reverse = Nat.digits 2 N)
    (hmod : N % 2 ^ (k + 1) = 1 + 2 ^ k) :
    1 + 1 / (2 : ℝ) ^ k ≤ (N : ℝ) / (2 : ℝ) ^ e := by
  have hq := leading_one_zero_one_quotient hk (by omega) hp hmod
  rw [hlen] at hq
  have hbound := Nat.div_mul_le_self N (2 ^ (e + 1 - (k + 1)))
  rw [hq] at hbound
  have hpow : (2 : ℝ) ^ e = 2 ^ k * 2 ^ (e + 1 - (k + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ e)]
  have heq : (1 + 1 / (2 : ℝ) ^ k) * 2 ^ e =
      (1 + 2 ^ k) * 2 ^ (e + 1 - (k + 1)) := by
    rw [hpow]
    field_simp
    ring
  rw [heq]
  exact_mod_cast hbound

lemma exact_suffix_residue {X k : ℕ} (hX : 1 < X) (hk : 1 ≤ k)
    (hd : 2 ^ k ∣ X - 1) (hnd : ¬ 2 ^ (k + 1) ∣ X - 1) :
    X % 2 ^ (k + 1) = 1 + 2 ^ k := by
  obtain ⟨q, hq⟩ := hd
  have hXe : X = 2 ^ k * q + 1 := by omega
  have hqo : Odd q := by
    apply Nat.not_even_iff_odd.mp
    intro hev
    obtain ⟨r, hr⟩ := hev
    apply hnd
    refine ⟨r, ?_⟩
    rw [hq, hr, pow_succ]
    ring
  obtain ⟨r, hr⟩ := hqo
  have he : X = 2 ^ (k + 1) * r + (1 + 2 ^ k) := by
    rw [hXe, hr, pow_succ]
    ring
  have htwo : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hsmall : 1 + 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ]; omega
  rw [he, Nat.add_mod]
  simp [Nat.mod_eq_of_lt hsmall]

lemma residue_one_of_dvd {X k : ℕ} (hX : 1 < X) (hk : 1 ≤ k)
    (hd : 2 ^ k ∣ X - 1) : X % 2 ^ k = 1 := by
  have he : 1 ≡ X [MOD 2 ^ k] := (Nat.modEq_iff_dvd' (by omega)).mpr hd
  have htwo : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < 2 ^ k by omega)] using he.symm

/-- A palindrome with an exact low zero block cannot remain palindromic under
any dilation in the stated interval. -/
theorem not_palindromic_power {X k m : ℕ} (hX : 1 < X) (hk : 3 ≤ k)
    (hd : 2 ^ k ∣ X - 1) (hnd : ¬ 2 ^ (k + 1) ∣ X - 1)
    (hp : (Nat.digits 2 X).reverse = Nat.digits 2 X)
    (hm : 2 ≤ m) (hcap : m ≤ 2 ^ (k - 2)) :
    (Nat.digits 2 (X ^ m)).reverse ≠ Nat.digits 2 (X ^ m) := by
  intro hpm
  have hXbig : 2 ^ k ≤ X := (Nat.le_of_dvd (by omega : 0 < X - 1) hd).trans (by omega)
  have hkL : k < (Nat.digits 2 X).length :=
    (Nat.lt_digits_length_iff (by decide) X).mpr hXbig
  let e := (Nat.digits 2 X).length - 1
  have he : (Nat.digits 2 X).length = e + 1 := by dsimp [e]; omega
  have hke : k ≤ e := by omega
  let y : ℝ := (X : ℝ) / (2 : ℝ) ^ e
  have hylo : 1 + 1 / (2 : ℝ) ^ k ≤ y :=
    normalized_lower (by omega) hke he hp (exact_suffix_residue hX (by omega) hd hnd)
  have hyhi : y < 1 + 2 / (2 : ℝ) ^ k :=
    normalized_upper (by omega) (by omega) he hp (residue_one_of_dvd hX (by omega) hd)
  have hpowk : (2 : ℝ) ^ k = 4 * 2 ^ (k - 2) := by
    calc (2 : ℝ) ^ k = 2 ^ ((k - 2) + 2) := by congr 1; omega
      _ = 4 * 2 ^ (k - 2) := by rw [pow_add]; ring
  have hmreal : (m : ℝ) ≤ (2 : ℝ) ^ k / 4 := by
    calc (m : ℝ) ≤ 2 ^ (k - 2) := by exact_mod_cast hcap
      _ = (2 : ℝ) ^ k / 4 := by rw [hpowk]; ring
  obtain ⟨hlow, hhigh⟩ := normalized_power_bounds (by positivity : (0 : ℝ) < 2 ^ k)
    hm hmreal hylo hyhi
  have hypow : y ^ m = (X ^ m : ℕ) / (2 : ℝ) ^ (e * m) := by
    simp [y, div_pow, pow_mul]
  have hy1 : 1 ≤ y := by
    have : 0 < (1 : ℝ) / 2 ^ k := by positivity
    linarith
  have hy1m : 1 ≤ y ^ m := by simpa using pow_le_pow_left₀ (by norm_num) hy1 m
  have hnatlo : 2 ^ (e * m) ≤ X ^ m := by
    rw [hypow, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (e * m))] at hy1m
    simp only [one_mul] at hy1m
    exact_mod_cast hy1m
  have hnathi : X ^ m < 2 ^ (e * m + 1) := by
    rw [hypow, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (e * m))] at hhigh
    have hh : ((X ^ m : ℕ) : ℝ) < (2 : ℝ) ^ (e * m + 1) := by
      rw [pow_succ]
      nlinarith
    exact_mod_cast hh
  have hlenm : (Nat.digits 2 (X ^ m)).length = e * m + 1 := by
    have hle := (Nat.digits_length_le_iff (by decide) (X ^ m)).mpr hnathi
    have hlt := (Nat.lt_digits_length_iff (by decide) (X ^ m)).mpr hnatlo
    omega
  have hmodm : X ^ m % 2 ^ k = 1 := by
    rw [Nat.pow_mod, residue_one_of_dvd hX (by omega) hd]
    simp [Nat.mod_eq_of_lt (show 1 < 2 ^ k by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)
      simp at this
      omega)]
  have hupper := normalized_upper (by omega : 1 ≤ k) (by nlinarith : k ≤ e * m + 1)
    hlenm hpm hmodm
  rw [hypow] at hlow
  linarith

/-- Even exponents forbid all multiplicative shifts up to their 2-part. -/
theorem even_exponent_not_multiple {n m : ℕ} (hn : 0 < n) (heven : Even n)
    (hp : (Nat.digits 2 (3 ^ n)).reverse = Nat.digits 2 (3 ^ n))
    (hm : 2 ≤ m) (hcap : m ≤ 2 ^ padicValNat 2 n) :
    (Nat.digits 2 (3 ^ (n * m))).reverse ≠ Nat.digits 2 (3 ^ (n * m)) := by
  have hX : 1 < 3 ^ n := one_lt_pow₀ (by decide) (by omega)
  have hnval : 1 ≤ padicValNat 2 n := one_le_padicValNat_of_dvd (by omega)
    (even_iff_two_dvd.mp heven)
  have hv4 : padicValNat 2 4 = 2 := by
    change padicValNat 2 (2 ^ 2) = 2
    exact padicValNat.prime_pow 2
  have hv' := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide)
    (by omega : n ≠ 0) heven
  norm_num [hv4] at hv'
  have hv : padicValNat 2 (3 ^ n - 1) = padicValNat 2 n + 2 := by omega
  have hd : 2 ^ (padicValNat 2 n + 2) ∣ 3 ^ n - 1 := by
    rw [← hv]
    exact pow_padicValNat_dvd
  have hnd : ¬ 2 ^ (padicValNat 2 n + 2 + 1) ∣ 3 ^ n - 1 := by
    rw [← hv]
    exact pow_succ_padicValNat_not_dvd (by omega)
  have hh := not_palindromic_power hX (by omega : 3 ≤ padicValNat 2 n + 2)
    hd hnd hp hm (by simpa using hcap)
  simpa only [pow_mul] using hh

end BinaryPalindromeMultiples
