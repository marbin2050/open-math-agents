import Mathlib

/-!
Prime-adic obstructions to sparse palindromic powers for OEIS A367857.
All natural-number subtractions below have positive minuends in applications.
-/

namespace PalindromeSparseDigits

lemma first_order_binomial {R : Type*} [CommRing R] (x : R) (hx : x ^ 2 = 0)
    (n : ℕ) : (1 + x) ^ n = 1 + n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    push_cast
    linear_combination (n : R) * hx

/-- The first-order binomial congruence supplies the full base divisor. -/
theorem base_dvd_exponent_of_square_dvd {b n : ℕ} (hb : 2 ≤ b)
    (hd : b ^ 2 ∣ (b + 1) ^ n - 1) : b ∣ n := by
  have hle : 1 ≤ (b + 1) ^ n := by
    have := pow_pos (by omega : 0 < b + 1) n
    omega
  have hz : (b : ZMod (b ^ 2)) ^ 2 = 0 := by norm_cast; simp
  have he := (ZMod.natCast_eq_zero_iff ((b + 1) ^ n - 1) (b ^ 2)).mpr hd
  rw [Nat.cast_sub hle, Nat.cast_one, Nat.cast_pow, Nat.cast_add, Nat.cast_one,
    add_comm (b : ZMod (b ^ 2)), first_order_binomial _ hz] at he
  have hmul : b ^ 2 ∣ b * n := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination he
  rw [pow_two] at hmul
  exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < b)).mp hmul

lemma power_sub_one_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    0 < (b + 1) ^ n - 1 := by
  have : 1 < (b + 1) ^ n := one_lt_pow₀ (by omega) (by omega)
  omega

/-- The ordinary LTE formula, specialized to an odd prime divisor of the base. -/
lemma odd_prime_valuation {b n p : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    (hp : p.Prime) (hpo : Odd p) (hpb : p ∣ b) :
    padicValNat p ((b + 1) ^ n - 1) = padicValNat p b + padicValNat p n := by
  have : Fact p.Prime := ⟨hp⟩
  simpa using padicValNat.pow_sub_pow hpo (x := b + 1) (y := 1)
    (by omega) (by simpa using hpb) (by
      intro h
      have := Nat.dvd_sub h hpb
      simp at this
      exact hp.ne_one this) (by omega : n ≠ 0)

/-- LTE at 2 when the base is divisible by 4. -/
lemma four_dvd_valuation {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (h4 : 4 ∣ b) :
    padicValNat 2 ((b + 1) ^ n - 1) = padicValNat 2 b + padicValNat 2 n := by
  have hxy : (4 : ℤ) ∣ ((b + 1 : ℕ) : ℤ) - 1 := by
    simpa using (Int.natCast_dvd_natCast.mpr h4)
  have hx : ¬ (2 : ℤ) ∣ ((b + 1 : ℕ) : ℤ) := by
    norm_cast
    omega
  have he : emultiplicity 2 ((b + 1) ^ n - 1) =
      emultiplicity 2 b + emultiplicity 2 n := by
    iterate 3 rw [← Int.natCast_emultiplicity]
    rw [Int.ofNat_sub (by
      have := power_sub_one_pos hb hn
      omega : 1 ≤ (b + 1) ^ n)]
    push_cast
    simpa using Int.two_pow_sub_pow' n hxy hx
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_add]
  rw [padicValNat_eq_emultiplicity (by
    exact (power_sub_one_pos hb hn).ne'),
    padicValNat_eq_emultiplicity (by omega : b ≠ 0),
    padicValNat_eq_emultiplicity (by omega : n ≠ 0)]
  exact he

/-- A low block of zeroes forces a prime-power divisor of the exponent. -/
lemma exponent_divisor_of_valuation {b n k p : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    (hp : p.Prime) (hpb : p ∣ b) (hd : b ^ k ∣ (b + 1) ^ n - 1)
    (hv : padicValNat p ((b + 1) ^ n - 1) = padicValNat p b + padicValNat p n) :
    p ^ (k - 1) ∣ n := by
  have : Fact p.Prime := ⟨hp⟩
  have hpv : 1 ≤ padicValNat p b := one_le_padicValNat_of_dvd (by omega) hpb
  have hh : p ^ (k * padicValNat p b) ∣ (b + 1) ^ n - 1 := by
    rw [Nat.mul_comm k, pow_mul]
    exact (pow_dvd_pow_of_dvd pow_padicValNat_dvd k).trans hd
  have hvk := (padicValNat_dvd_iff_le (power_sub_one_pos hb hn).ne').mp hh
  rw [hv] at hvk
  apply (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mpr
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one]
    nlinarith

theorem odd_prime_exponent_divisor {b n k p : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    (hp : p.Prime) (hpo : Odd p) (hpb : p ∣ b) (hd : b ^ k ∣ (b + 1) ^ n - 1) :
    p ^ (k - 1) ∣ n :=
  exponent_divisor_of_valuation hb hn hp hpb hd (odd_prime_valuation hb hn hp hpo hpb)

theorem four_dvd_exponent_divisor {b n k : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    (h4 : 4 ∣ b) (hd : b ^ k ∣ (b + 1) ^ n - 1) :
    2 ^ (k - 1) ∣ n :=
  exponent_divisor_of_valuation hb hn Nat.prime_two (dvd_trans (by decide) h4) hd
    (four_dvd_valuation hb hn h4)

/-- The exceptional binary base loses one additional power of 2. -/
theorem binary_exponent_divisor {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (hd : 2 ^ k ∣ 3 ^ n - 1) : 2 ^ (k - 2) ∣ n := by
  have hsq : 2 ^ 2 ∣ 3 ^ n - 1 := (pow_dvd_pow 2 hk).trans hd
  have htwo : 2 ∣ n := base_dvd_exponent_of_square_dvd (by decide) hsq
  have hv := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide)
    (by omega : n ≠ 0) (even_iff_two_dvd.mpr htwo)
  have hv4 : padicValNat 2 4 = 2 := by
    change padicValNat 2 (2 ^ 2) = 2
    exact padicValNat.prime_pow 2
  norm_num [hv4] at hv
  have hvk := (padicValNat_dvd_iff_le (show 3 ^ n - 1 ≠ 0 by
    have := power_sub_one_pos (b := 2) (by decide) hn
    simpa using this.ne')).mp hd
  exact (padicValNat_dvd_iff_le (by omega : n ≠ 0)).mpr (by omega)

lemma prime_divisor_or_four {b : ℕ} (hb : 2 ≤ b) :
    b = 2 ∨ 4 ∣ b ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ b := by
  obtain ⟨t, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : b ≠ 0)
  by_cases h : m = 1
  · subst m
    simp only [mul_one] at he
    rcases t with _ | (_ | t)
    · simp at he; omega
    · left; simpa using he
    · right; left
      rw [he]
      change 2 ^ 2 ∣ 2 ^ (t + 1 + 1)
      exact pow_dvd_pow 2 (by omega)
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
    right; right
    refine ⟨p, hp, hp.odd_of_ne_two ?_, ?_⟩
    · intro htwo
      subst p
      exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hd)
    · rw [he]
      exact hd.trans (dvd_mul_left m _)

/-- A uniform lower bound for the exponent from a long zero suffix. -/
theorem exponent_lower_bound {b n k : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (hk : 2 ≤ k)
    (hd : b ^ k ∣ (b + 1) ^ n - 1) : 2 ^ (k - 2) ≤ n := by
  rcases prime_divisor_or_four hb with rfl | h4 | ⟨p, hp, hpo, hpb⟩
  · exact Nat.le_of_dvd hn (binary_exponent_divisor hn hk hd)
  · have hn2 := Nat.le_of_dvd hn (four_dvd_exponent_divisor hb hn h4 hd)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k - 2 ≤ k - 1)).trans hn2
  · have hnp := Nat.le_of_dvd hn (odd_prime_exponent_divisor hb hn hp hpo hpb hd)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k - 2 ≤ k - 1)).trans
      ((Nat.pow_le_pow_left hp.two_le _).trans hnp)

/-- This growth comparison makes the eventual search genuinely finite. -/
theorem small_exponent_of_sparse_bounds {b n k : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    (hd : b ^ k ∣ (b + 1) ^ n - 1) (hsize : (b + 1) ^ n < b ^ (2 * k + 1)) :
    n ≤ 2 * k ∧ k ≤ 5 ∧ n ≤ 10 := by
  have hnk : n ≤ 2 * k := by
    by_contra h
    have hh : b ^ (2 * k + 1) ≤ (b + 1) ^ n :=
      (Nat.pow_le_pow_left (by omega : b ≤ b + 1) _).trans
        (Nat.pow_le_pow_right (by omega : 0 < b + 1) (by omega))
    omega
  have hk : k ≤ 5 := by
    by_contra h
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 6 := ⟨k - 6, by omega⟩
    have hlo := exponent_lower_bound hb hn (by omega) hd
    have hex : t < 2 ^ t := Nat.lt_two_pow_self
    simp only [show t + 6 - 2 = t + 4 by omega, pow_add] at hlo
    norm_num at hlo
    nlinarith
  exact ⟨hnk, hk, by omega⟩

/-- Only 42 base/exponent pairs are needed after the divisibility bounds. -/
lemma finite_nonpalindromes : ∀ n ∈ Finset.Icc 4 10, ∀ b ∈ Finset.Icc 2 n,
    (Nat.digits b ((b + 1) ^ n)).reverse ≠ Nat.digits b ((b + 1) ^ n) := by
  decide +kernel

/-- Excludes every palindrome with a sufficiently long low zero block relative
to its total size. In particular this is the arithmetic obstruction needed for
palindromes with at most three nonzero digits. -/
theorem no_palindrome_of_sparse_bounds {b n k : ℕ} (hb : 2 ≤ b) (hn : 4 ≤ n)
    (hd : b ^ k ∣ (b + 1) ^ n - 1) (hsize : (b + 1) ^ n < b ^ (2 * k + 1)) :
    (Nat.digits b ((b + 1) ^ n)).reverse ≠ Nat.digits b ((b + 1) ^ n) := by
  obtain ⟨hnk, hk, hn10⟩ := small_exponent_of_sparse_bounds hb (by omega) hd hsize
  have h2 : 2 ≤ k := by omega
  have hsq : b ^ 2 ∣ (b + 1) ^ n - 1 := (pow_dvd_pow b h2).trans hd
  have hbn : b ∣ n := base_dvd_exponent_of_square_dvd hb hsq
  have hle : b ≤ n := Nat.le_of_dvd (by omega) hbn
  exact finite_nonpalindromes n (Finset.mem_Icc.mpr ⟨hn, hn10⟩)
    b (Finset.mem_Icc.mpr ⟨hb, hle⟩)

lemma inner_sparse_form {l : List ℕ} (hp : l.Palindrome) :
    l.countP (· != 0) ≤ 1 →
    (∃ t, l = List.replicate t 0) ∨
      ∃ t c, l = List.replicate t 0 ++ [c] ++ List.replicate t 0 := by
  induction hp with
  | nil => exact fun _ => Or.inl ⟨0, rfl⟩
  | singleton x => exact fun _ => Or.inr ⟨0, x, by simp⟩
  | @cons_concat x l hp ih =>
    intro h
    by_cases hx : x = 0
    · subst x
      have hl : l.countP (· != 0) ≤ 1 := by simpa using h
      rcases ih hl with ⟨t, rfl⟩ | ⟨t, c, rfl⟩
      · left
        refine ⟨t + 2, ?_⟩
        change 0 :: (List.replicate t 0 ++ [0]) = 0 :: (0 :: List.replicate t 0)
        rw [← List.replicate_succ', List.replicate_succ]
      · right
        refine ⟨t + 1, c, ?_⟩
        have hz : List.replicate t 0 ++ [0] = 0 :: List.replicate t 0 := by
          rw [← List.replicate_succ', List.replicate_succ]
        simp only [List.replicate_succ, List.append_assoc, List.cons_append, hz]
    · simp [List.countP_append, hx] at h

lemma symmetric_form_size {b k c : ℕ} (hb : 2 ≤ b) (hk : 0 < k) (hc : c < b) :
    b ^ (2 * k) + c * b ^ k + 1 < b ^ (2 * k + 1) := by
  have hbk : b ≤ b ^ k := by
    calc b = b ^ 1 := by simp
      _ ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk
  have he : b ^ (2 * k) = (b ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
  have ht : c * b ^ k + 1 < b ^ (2 * k) := by
    rw [he]
    nlinarith
  rw [pow_succ]
  nlinarith [Nat.zero_le (b ^ (2 * k))]

/-- Every palindromic power in the OEIS problem with at most three nonzero
digits has exponent at most three. This holds uniformly over all bases. -/
theorem exponent_le_three_of_sparse_palindrome {b n : ℕ} (hb : 2 ≤ b)
    (hp : (Nat.digits b ((b + 1) ^ n)).reverse = Nat.digits b ((b + 1) ^ n))
    (hs : (Nat.digits b ((b + 1) ^ n)).countP (· != 0) ≤ 3) : n ≤ 3 := by
  by_contra hn
  have hn4 : 4 ≤ n := by omega
  have hlarge : b < (b + 1) ^ n := by
    have hpow := Nat.pow_le_pow_right (show 0 < b + 1 by omega) (show 1 ≤ n by omega)
    have hh : b + 1 ≤ (b + 1) ^ n := by simpa using hpow
    exact lt_of_lt_of_le (Nat.lt_succ_self b) hh
  have hlast : (b + 1) ^ n % b = 1 := by
    rw [Nat.pow_mod]
    simp [Nat.mod_eq_of_lt (show 1 < b by omega)]
  have hpal := List.Palindrome.of_reverse_eq hp
  generalize hL : Nat.digits b ((b + 1) ^ n) = L at hpal hs
  have hvalue : Nat.ofDigits b L = (b + 1) ^ n := by
    rw [← hL, Nat.ofDigits_digits]
  have hdigit : ∀ d ∈ L, d < b := by
    intro d hd
    exact Nat.digits_lt_base hb (by rwa [hL])
  cases hpal with
  | nil => simp at hvalue; omega
  | singleton x =>
    have hx := hdigit x (by simp)
    simp [Nat.ofDigits] at hvalue
    omega
  | @cons_concat x l hl =>
    have hxlt := hdigit x (by simp)
    have hx : x = 1 := by
      have heq := congrArg (fun z => z % b) hvalue
      simpa [Nat.ofDigits_cons, Nat.add_mod, Nat.mod_eq_of_lt hxlt, hlast] using heq
    subst x
    have hsinner : l.countP (· != 0) ≤ 1 := by
      simp [List.countP_append] at hs
      omega
    rcases inner_sparse_form hl hsinner with ⟨t, rfl⟩ | ⟨t, c, rfl⟩
    · have he : (b + 1) ^ n = b ^ (t + 1) + 1 := by
        simpa [Nat.ofDigits_cons, Nat.ofDigits_append, pow_succ, mul_comm, add_comm]
          using hvalue.symm
      have hd : b ^ (t + 1) ∣ (b + 1) ^ n - 1 := by simp [he]
      have hsize : (b + 1) ^ n < b ^ (2 * (t + 1) + 1) := by
        calc (b + 1) ^ n = b ^ (t + 1) + 1 := he
          _ ≤ b ^ (2 * (t + 1)) + 1 := Nat.add_le_add_right
            (Nat.pow_le_pow_right (by omega) (by omega)) 1
          _ < b ^ (2 * (t + 1) + 1) := by
            simpa using symmetric_form_size hb (show 0 < t + 1 by omega) (show 0 < b by omega)
      exact no_palindrome_of_sparse_bounds hb hn4 hd hsize hp

    · have hc : c < b := hdigit c (by simp)
      have he : (b + 1) ^ n = b ^ (2 * (t + 1)) + c * b ^ (t + 1) + 1 := by
        rw [← hvalue]
        simp [Nat.ofDigits_cons, Nat.ofDigits_append, pow_mul, pow_succ]
        ring
      have hd : b ^ (t + 1) ∣ (b + 1) ^ n - 1 := by
        rw [he, Nat.add_sub_cancel]
        exact dvd_add (pow_dvd_pow b (by omega)) (dvd_mul_left _ _)
      have hsize : (b + 1) ^ n < b ^ (2 * (t + 1) + 1) := by
        rw [he]
        exact symmetric_form_size hb (by omega) hc
      exact no_palindrome_of_sparse_bounds hb hn4 hd hsize hp

end PalindromeSparseDigits
