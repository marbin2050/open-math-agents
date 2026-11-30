import Mathlib

/-!
Deterministic suffix information for OEIS A367857.  This file does not formalize
the analytic density estimate in the companion note.
-/

namespace PalindromeBases

lemma truncated_binomial {R : Type*} [CommRing R] (x : R) (hx : x ^ 3 = 0)
    (n : ℕ) :
    (1 + x) ^ n = 1 + n * x + (n.choose 2 : R) * x ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    linear_combination (n.choose 2 : R) * hx

/-- A uniform period valid for every integral base, including even bases. -/
theorem pow_period_mod_cube (b n : ℕ) :
    (b + 1) ^ (n + 2 * b ^ 2) % b ^ 3 = (b + 1) ^ n % b ^ 3 := by
  have hc : (2 * b ^ 2).choose 2 = b ^ 2 * (2 * b ^ 2 - 1) := by
    rw [Nat.choose_two_right]
    rw [show 2 * b ^ 2 * (2 * b ^ 2 - 1) =
      b ^ 2 * (2 * b ^ 2 - 1) * 2 by ring, Nat.mul_div_cancel _ (by decide)]
  have hb : (b : ZMod (b ^ 3)) ^ 3 = 0 := by
    norm_cast
    simp
  have hpow : ((b + 1 : ℕ) : ZMod (b ^ 3)) ^ (2 * b ^ 2) = 1 := by
    rw [Nat.cast_add, Nat.cast_one, add_comm, truncated_binomial _ hb, hc]
    push_cast
    have hb4 : (b : ZMod (b ^ 3)) ^ 4 = 0 := by
      rw [show (4 : ℕ) = 3 + 1 by decide, pow_add, hb, zero_mul]
    linear_combination 2 * hb + ((2 * b ^ 2 - 1 : ℕ) : ZMod (b ^ 3)) * hb4
  have he : (((b + 1) ^ (n + 2 * b ^ 2) : ℕ) : ZMod (b ^ 3)) =
      (((b + 1) ^ n : ℕ) : ZMod (b ^ 3)) := by
    simp only [Nat.cast_pow]
    rw [pow_add, hpow, mul_one]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp he

theorem pow_period_mul_mod_cube (b n q : ℕ) :
    (b + 1) ^ (n + q * (2 * b ^ 2)) % b ^ 3 = (b + 1) ^ n % b ^ 3 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show n + (q + 1) * (2 * b ^ 2) =
      (n + q * (2 * b ^ 2)) + 2 * b ^ 2 by ring,
      pow_period_mod_cube, ih]

theorem pow_mod_cube_eq_residue (b n : ℕ) :
    (b + 1) ^ n % b ^ 3 = (b + 1) ^ (n % (2 * b ^ 2)) % b ^ 3 := by
  have he : n = n % (2 * b ^ 2) + (n / (2 * b ^ 2)) * (2 * b ^ 2) := by
    simpa [Nat.mul_comm] using (Nat.mod_add_div n (2 * b ^ 2)).symm
  conv_lhs => rw [he]
  exact pow_period_mul_mod_cube b _ _

theorem last_digit_one (b n : ℕ) (hb : 2 ≤ b) :
    (b + 1) ^ n % b = 1 := by
  rw [Nat.pow_mod]
  simp [Nat.mod_eq_of_lt (show 1 < b by omega)]

/-- Palindromicity turns the final three digits into a fixed leading word. -/
theorem reversed_leading_word (b N r : ℕ) (hb : 2 ≤ b)
    (hp : (Nat.digits b N).reverse = Nat.digits b N) :
    Nat.ofDigits b (((Nat.digits b N).reverse).take r) = N % b ^ r := by
  rw [hp, Nat.self_mod_pow_eq_ofDigits_take r N hb]

/-- The usual numerical leading block is the reversal of the low digit block.
If `r` is at most the digit length, the quotient is precisely the first `r`
digits in their usual numerical order. -/
theorem leading_block_of_palindrome (b N r : ℕ) (hb : 2 ≤ b)
    (hp : (Nat.digits b N).reverse = Nat.digits b N) :
    N / b ^ ((Nat.digits b N).length - r) =
      Nat.ofDigits b (((Nat.digits b N).take r).reverse) := by
  rw [Nat.self_div_pow_eq_ofDigits_drop _ N hb, List.reverse_take, hp]

/-- The same leading-word value is forced on each arithmetic progression. -/
theorem periodic_leading_word (b n : ℕ) (hb : 2 ≤ b)
    (hp : (Nat.digits b ((b + 1) ^ (n + 2 * b ^ 2))).reverse =
      Nat.digits b ((b + 1) ^ (n + 2 * b ^ 2))) :
    Nat.ofDigits b
      (((Nat.digits b ((b + 1) ^ (n + 2 * b ^ 2))).reverse).take 3) =
      (b + 1) ^ n % b ^ 3 := by
  rw [reversed_leading_word b _ 3 hb hp, pow_period_mod_cube]

end PalindromeBases
