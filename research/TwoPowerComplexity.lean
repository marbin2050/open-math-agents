import FormalConjectures.Mathoverflow.«75792»

/-! Exact size restrictions and propagation of hypothetical savings for Guy's question.
These are consequences of the classical size bound and multiplication of expressions,
not a proof of the powers-of-two conjecture or a claim of mathematical priority. -/

-- Credit: @marbin2050

namespace TwoPowerComplexity

open Mathoverflow75792

private theorem budget_pos {m a : ℕ} (h : Reachable m a) : 0 < a := by
  obtain ⟨_, k, _, hk⟩ := h.dec
  omega

private theorem value_one_of_budget_one {m a : ℕ} (h : Reachable m a)
    (ha : a = 1) : m = 1 := by
  cases h with
  | one => rfl
  | add h₁ h₂ => have := budget_pos h₁; have := budget_pos h₂; omega
  | mul h₁ h₂ => have := budget_pos h₁; have := budget_pos h₂; omega

private theorem cube_add_le (x y : ℕ) :
    (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  zify
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ x + y by positivity)
    (sq_nonneg ((x : ℤ) - y))]

private theorem cube_succ_bound {m a : ℕ} (h : Reachable m a)
    (ih : m ^ 3 ≤ 3 ^ a) : (m + 1) ^ 3 ≤ 3 ^ (a + 1) := by
  have ha := budget_pos h
  by_cases hm : m = 1
  · subst m
    have := Nat.pow_le_pow_right (by decide : 1 ≤ (3 : ℕ)) (by omega : 2 ≤ a + 1)
    norm_num at this ⊢
    omega
  by_cases hm2 : m = 2
  · subst m
    have ha2 : 2 ≤ a := by
      by_contra! hh
      have := value_one_of_budget_one h (by omega)
      omega
    have := Nat.pow_le_pow_right (by decide : 1 ≤ (3 : ℕ)) (by omega : 3 ≤ a + 1)
    norm_num at this ⊢
    omega
  have hmpos : 0 < m := by
    obtain ⟨k, _, hk, _⟩ := h.dec
    omega
  have hm3 : 3 ≤ m := by omega
  have hs : (m + 1) ^ 3 ≤ 3 * m ^ 3 := by
    nlinarith [Nat.mul_le_mul_right (m ^ 2) hm3, Nat.mul_le_mul_right m hm3]
  calc
    (m + 1) ^ 3 ≤ 3 * m ^ 3 := hs
    _ ≤ 3 * 3 ^ a := Nat.mul_le_mul_left 3 ih
    _ = 3 ^ (a + 1) := by ring

/-- The classical universal size bound, expressed without real logarithms. -/
theorem reachable_cube_bound {m a : ℕ} (h : Reachable m a) : m ^ 3 ≤ 3 ^ a := by
  induction h with
  | one => norm_num
  | @add m n a b hm hn ih₁ ih₂ =>
    by_cases ha : a = 1
    · have hm1 := value_one_of_budget_one hm ha
      subst m
      subst a
      simpa [Nat.add_comm] using cube_succ_bound hn ih₂
    by_cases hb : b = 1
    · have hn1 := value_one_of_budget_one hn hb
      subst n
      subst b
      exact cube_succ_bound hm ih₁
    have ha2 : 2 ≤ a := by have := budget_pos hm; omega
    have hb2 : 2 ≤ b := by have := budget_pos hn; omega
    have hA : 8 ≤ 3 ^ a := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ (3 : ℕ)) ha2
      norm_num at this
      omega
    have hB : 8 ≤ 3 ^ b := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ (3 : ℕ)) hb2
      norm_num at this
      omega
    have hAB : 4 * (3 ^ a + 3 ^ b) ≤ 3 ^ a * 3 ^ b := by
      nlinarith [Nat.mul_le_mul_left (3 ^ a) hB, Nat.mul_le_mul_right (3 ^ b) hA]
    calc
      (m + n) ^ 3 ≤ 4 * (m ^ 3 + n ^ 3) := cube_add_le m n
      _ ≤ 4 * (3 ^ a + 3 ^ b) := Nat.mul_le_mul_left 4 (Nat.add_le_add ih₁ ih₂)
      _ ≤ 3 ^ a * 3 ^ b := hAB
      _ = 3 ^ (a + b) := (pow_add _ _ _).symm
  | @mul m n a b hm hn ih₁ ih₂ =>
    calc
      (m * n) ^ 3 = m ^ 3 * n ^ 3 := mul_pow _ _ _
      _ ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul ih₁ ih₂
      _ = 3 ^ (a + b) := (pow_add _ _ _).symm

theorem complexity_cube_bound (m : ℕ) (hm : 0 < m) :
    m ^ 3 ≤ 3 ^ complexity m := reachable_cube_bound (Reachable.complexity hm)

/-- A necessary exact integer inequality for any cheap additive representation. -/
theorem additive_product_bound {x y a b n : ℕ}
    (hx : Reachable x a) (hy : Reachable y b) (hc : a + b < 2 * n) :
    (x * y) ^ 3 ≤ 3 ^ (2 * n - 1) := by
  calc
    (x * y) ^ 3 = x ^ 3 * y ^ 3 := mul_pow _ _ _
    _ ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul (reachable_cube_bound hx) (reachable_cube_bound hy)
    _ = 3 ^ (a + b) := (pow_add _ _ _).symm
    _ ≤ 3 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem min_product_bound {m x y : ℕ} (hx : m ≤ x) (hy : m ≤ y) :
    m * (x + y - m) ≤ x * y := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hy
  have he : m + u + (m + v) - m = m + u + v := by omega
  rw [he]
  nlinarith

/-- The sharper extreme-pair bound keeps the known sum rather than half of it. -/
theorem common_two_power_sharp_necessary {x y a b n r : ℕ}
    (hs : x + y = 2 ^ n) (hx : Reachable x a) (hy : Reachable y b)
    (hdx : 2 ^ r ∣ x) (hdy : 2 ^ r ∣ y) (hc : a + b < 2 * n) :
    (2 ^ r * (2 ^ n - 2 ^ r)) ^ 3 ≤ 3 ^ (2 * n - 1) := by
  have hxp : 0 < x := by obtain ⟨k, _, hk, _⟩ := hx.dec; omega
  have hyp : 0 < y := by obtain ⟨k, _, hk, _⟩ := hy.dec; omega
  have hp := min_product_bound (Nat.le_of_dvd hxp hdx) (Nat.le_of_dvd hyp hdy)
  rw [hs] at hp
  exact (Nat.pow_le_pow_left hp 3).trans (additive_product_bound hx hy hc)

/-- Common divisibility by 2^r is limited by the total budget, without logarithms. -/
theorem common_two_power_necessary {x y a b n r : ℕ}
    (hn : 0 < n) (hs : x + y = 2 ^ n)
    (hx : Reachable x a) (hy : Reachable y b)
    (hdx : 2 ^ r ∣ x) (hdy : 2 ^ r ∣ y) (hc : a + b < 2 * n) :
    2 ^ (3 * (n + r - 1)) ≤ 3 ^ (2 * n - 1) := by
  have hxp : 0 < x := by obtain ⟨k, _, hk, _⟩ := hx.dec; omega
  have hyp : 0 < y := by obtain ⟨k, _, hk, _⟩ := hy.dec; omega
  have hxl : 2 ^ r ≤ x := Nat.le_of_dvd hxp hdx
  have hyl : 2 ^ r ≤ y := Nat.le_of_dvd hyp hdy
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hbase : 2 ^ (n + r - 1) ≤ x * y := by
    have he : 2 ^ (n + r - 1) = 2 ^ r * 2 ^ (n - 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [he]
    rcases le_total x y with hxy | hyx
    · have hhalf : 2 ^ (n - 1) ≤ y := by omega
      exact Nat.mul_le_mul hxl hhalf
    · have hhalf : 2 ^ (n - 1) ≤ x := by omega
      simpa [Nat.mul_comm] using Nat.mul_le_mul hyl hhalf
  calc
    2 ^ (3 * (n + r - 1)) = (2 ^ (n + r - 1)) ^ 3 := by rw [← pow_mul]; ring
    _ ≤ (x * y) ^ 3 := Nat.pow_le_pow_left hbase 3
    _ ≤ 3 ^ (2 * n - 1) := additive_product_bound hx hy hc

/-- An explicit infinite class of common-factor cases excluded by the size bound. -/
theorem no_cheap_common_two_power {x y a b n r : ℕ}
    (hn : 0 < n) (hs : x + y = 2 ^ n)
    (hx : Reachable x a) (hy : Reachable y b)
    (hdx : 2 ^ r ∣ x) (hdy : 2 ^ r ∣ y)
    (hr : n ≤ 17 * (r - 1)) : ¬ a + b < 2 * n := by
  intro hc
  have h := Nat.pow_le_pow_left (common_two_power_necessary hn hs hx hy hdx hdy hc) 17
  have hconst : (3 : ℕ) ^ 34 < 2 ^ 54 := by norm_num
  have hc' := pow_lt_pow_left₀ hconst (by positivity) (Nat.ne_of_gt hn)
  have hlow : 3 ^ ((2 * n - 1) * 17) ≤ (3 ^ 34) ^ n := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have hupp : (2 ^ 54) ^ n ≤ 2 ^ ((3 * (n + r - 1)) * 17) := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    omega
  rw [← pow_mul, ← pow_mul] at h
  exact (not_lt_of_ge h) (lt_of_le_of_lt hlow (lt_of_lt_of_le hc' hupp))

/-- At the first exponent beyond He's reported range, divisibility by 128 is excluded. -/
theorem no_cheap_common_128_at_127 {x y a b : ℕ}
    (hs : x + y = 2 ^ 127) (hx : Reachable x a) (hy : Reachable y b)
    (hdx : 128 ∣ x) (hdy : 128 ∣ y) : ¬ a + b < 254 := by
  intro hc
  have h := common_two_power_sharp_necessary (n := 127) (r := 7) hs hx hy
    (by norm_num; exact hdx) (by norm_num; exact hdy) hc
  exact (by decide +kernel :
    ¬ ((2 : ℕ) ^ 7 * (2 ^ 127 - 2 ^ 7)) ^ 3 ≤ 3 ^ 253) h

theorem no_cheap_common_256_at_127 {x y a b : ℕ}
    (hs : x + y = 2 ^ 127) (hx : Reachable x a) (hy : Reachable y b)
    (hdx : 256 ∣ x) (hdy : 256 ∣ y) : ¬ a + b < 254 := by
  exact no_cheap_common_128_at_127 hs hx hy
    (dvd_trans (by decide : 128 ∣ 256) hdx) (dvd_trans (by decide : 128 ∣ 256) hdy)

private theorem reachable_pow_budget {m a : ℕ} (h : Reachable m a)
    (q : ℕ) (hq : 0 < q) : Reachable (m ^ q) (q * a) := by
  induction q, hq using Nat.le_induction with
  | base => simpa using h
  | succ q hq ih => simpa [pow_succ, Nat.succ_mul] using ih.mul h

/-- Repeating a single representation gives an exact quotient/remainder budget. -/
theorem repeated_budget {r s : ℕ} (hr : 0 < r) (h : Reachable (2 ^ r) s)
    (n : ℕ) (hn : r ≤ n) :
    complexity (2 ^ n) ≤ (n / r) * s + 2 * (n % r) := by
  have hq : 0 < n / r := Nat.div_pos hn hr
  have hblock := reachable_pow_budget h (n / r) hq
  rw [← pow_mul] at hblock
  have hsplit : (r * (n / r)) + n % r = n := Nat.div_add_mod n r
  by_cases ht : n % r = 0
  · have he : r * (n / r) = n := by omega
    rw [he] at hblock
    simpa [ht] using hblock.complexity_le
  · have htail := Reachable.pow 2 (n % r) (by decide) (by omega)
    have hwhole := hblock.mul htail
    rw [← pow_add, hsplit] at hwhole
    exact hwhole.complexity_le

/-- A saving of d ones at r propagates to at least floor(n/r)*d at every n≥r. -/
theorem saving_propagates {r s : ℕ} (hr : 0 < r) (h : Reachable (2 ^ r) s)
    (hs : s ≤ 2 * r) (n : ℕ) (hn : r ≤ n) :
    complexity (2 ^ n) + (n / r) * (2 * r - s) ≤ 2 * n := by
  have hb := repeated_budget hr h n hn
  have hd := Nat.sub_add_cancel hs
  have he := Nat.div_add_mod n r
  have hm := congrArg (fun t : ℕ => (n / r) * t) hd
  nlinarith

theorem strict_saving_propagates {r s : ℕ} (hr : 0 < r)
    (h : Reachable (2 ^ r) s) (hs : s < 2 * r) (n : ℕ) (hn : r ≤ n) :
    complexity (2 ^ n) < 2 * n := by
  have hb := saving_propagates hr h (by omega) n hn
  have hq : 0 < n / r := Nat.div_pos hn hr
  have hd : 0 < 2 * r - s := by omega
  have := Nat.mul_pos hq hd
  omega

/-- A single saving also gives a uniform gap below slope two, at every later exponent. -/
theorem uniform_slope_gap {r s : ℕ} (hr : 0 < r)
    (h : Reachable (2 ^ r) s) (hs : s ≤ 2 * r) (n : ℕ) (hn : r ≤ n) :
    2 * r * complexity (2 ^ n) + (2 * r - s) * n ≤ 4 * r * n := by
  have hb := saving_propagates hr h hs n hn
  have hq : 0 < n / r := Nat.div_pos hn hr
  have ht : n % r < r := Nat.mod_lt n hr
  have he := Nat.div_add_mod n r
  have hqr : r ≤ r * (n / r) := by nlinarith
  have hnr : n ≤ 2 * r * (n / r) := by nlinarith
  have hmul := Nat.mul_le_mul_left (2 * r) hb
  have hd := Nat.mul_le_mul_left (2 * r - s) hnr
  nlinarith

/-- Equality at cofinally many exponents is already equivalent to Guy's full conjecture. -/
theorem cofinal_equality_iff :
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ complexity (2 ^ n) = 2 * n) ↔
      (∀ n : ℕ, 0 < n → complexity (2 ^ n) = 2 * n) := by
  constructor
  · intro hc r hr
    have hu := (Reachable.pow 2 r (by decide) hr).complexity_le
    by_contra he
    have hs : complexity (2 ^ r) < 2 * r := by omega
    obtain ⟨n, hn, _, heq⟩ := hc r
    have hh := strict_saving_propagates hr (Reachable.complexity (by positivity)) hs n hn
    omega
  · intro h N
    exact ⟨N + 1, by omega, by omega, h _ (by omega)⟩

/-- An arbitrarily close lower slope along cofinally many exponents suffices. -/
theorem cofinal_near_optimal_iff :
    (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ,
      N ≤ n ∧ 0 < n ∧ (2 - ε) * (n : ℝ) < complexity (2 ^ n)) ↔
      (∀ n : ℕ, 0 < n → complexity (2 ^ n) = 2 * n) := by
  constructor
  · intro hc r hr
    have hu := (Reachable.pow 2 r (by decide) hr).complexity_le
    by_contra he
    have hs : complexity (2 ^ r) < 2 * r := by omega
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    let ε : ℝ := 1 / (4 * (r : ℝ))
    have heps : 0 < ε := by dsimp [ε]; positivity
    have heps_eq : ε * (4 * (r : ℝ)) = 1 := by dsimp [ε]; field_simp
    obtain ⟨n, hn, hn0, hnear⟩ := hc ε heps r
    have hgap := uniform_slope_gap hr (Reachable.complexity (by positivity)) hs.le n hn
    have hd : 1 ≤ 2 * r - complexity (2 ^ r) := by omega
    have hnat : 2 * r * complexity (2 ^ n) + n ≤ 4 * r * n := by
      nlinarith [Nat.mul_le_mul_right n hd]
    have hreal : 2 * (r : ℝ) * complexity (2 ^ n) + n ≤ 4 * (r : ℝ) * n := by
      exact_mod_cast hnat
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnear' := mul_lt_mul_of_pos_left hnear (show (0 : ℝ) < 2 * r by positivity)
    have heps_n := congrArg (fun t : ℝ => t * n) heps_eq
    nlinarith
  · intro h ε heps N
    refine ⟨N + 1, by omega, by omega, ?_⟩
    rw [h _ (by omega)]
    push_cast
    nlinarith [mul_pos heps (show (0 : ℝ) < N + 1 by positivity)]

theorem cofinal_solves_registered
    (h : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ complexity (2 ^ n) = 2 * n) :
    type_of% @Mathoverflow75792.complexity_two_pow := cofinal_equality_iff.mp h

end TwoPowerComplexity

#print axioms TwoPowerComplexity.reachable_cube_bound
#print axioms TwoPowerComplexity.additive_product_bound
#print axioms TwoPowerComplexity.common_two_power_sharp_necessary
#print axioms TwoPowerComplexity.common_two_power_necessary
#print axioms TwoPowerComplexity.no_cheap_common_two_power
#print axioms TwoPowerComplexity.no_cheap_common_128_at_127
#print axioms TwoPowerComplexity.no_cheap_common_256_at_127
#print axioms TwoPowerComplexity.saving_propagates
#print axioms TwoPowerComplexity.strict_saving_propagates
#print axioms TwoPowerComplexity.uniform_slope_gap
#print axioms TwoPowerComplexity.cofinal_equality_iff
#print axioms TwoPowerComplexity.cofinal_near_optimal_iff
#print axioms TwoPowerComplexity.cofinal_solves_registered
