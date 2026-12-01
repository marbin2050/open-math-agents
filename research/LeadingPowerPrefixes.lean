import Mathlib

/-!+# Quantitative visits of an irrational rotation

Elementary ingredients for bounds on OEIS A088995. The Diophantine lower
bound is an explicit hypothesis: this file does not formalize Matveev's theorem.
The decimal prefix reduction is discussed, with its prior attribution, in the
companion LeadingPowerPrefixes.md.
-/

namespace LeadingPowerPrefixes

private theorem small_step (d t : ℝ) (hd : 0 < d) (hd1 : d ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) * d ≤ 2 ∧
      |(m : ℝ) * d - t| ≤ d := by
  let m := ⌊t / d⌋₊ + 1
  have hfloor := Nat.floor_le (div_nonneg ht0 hd.le)
  have hlt := Nat.lt_floor_add_one (t / d)
  have hmlo : t < (m : ℝ) * d := by
    exact (div_lt_iff₀ hd).mp (by simpa [m] using hlt)
  have hmhi : (m : ℝ) * d ≤ t + d := by
    have h := (le_div_iff₀ hd).mp hfloor
    dsimp [m]
    push_cast
    nlinarith
  refine ⟨m, by dsimp [m]; omega, by linarith, ?_⟩
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- A polynomial lower bound on rational approximation gives a polynomial
bound for visiting every interval. Only Dirichlet approximation is used here. -/
theorem quantitative_visit (α c : ℝ) (μ Q : ℕ) (hc : 0 < c) (hQ : 0 < Q)
    (lower : ∀ q : ℕ, 0 < q → ∀ p : ℤ,
      c / (q : ℝ) ^ μ ≤ |(q : ℝ) * α - p|)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ 2 * (Q : ℝ) ^ (μ + 1) / c ∧
      ∃ z : ℤ, |(k : ℝ) * α - z - β| ≤ 1 / ((Q : ℝ) + 1) := by
  obtain ⟨q, hq0, hqQ, happ⟩ := Real.exists_nat_abs_mul_sub_round_le α hQ
  let p : ℤ := round ((q : ℝ) * α)
  let e : ℝ := (q : ℝ) * α - p
  let d : ℝ := |e|
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hdlo : c / (q : ℝ) ^ μ ≤ d := lower q hq0 p
  have hd : 0 < d := lt_of_lt_of_le (div_pos hc (pow_pos hqr _)) hdlo
  have hdhi : d ≤ 1 / ((Q : ℝ) + 1) := happ
  have hd1 : d ≤ 1 := by
    have : 1 / ((Q : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    exact hdhi.trans this
  have hqpow : (q : ℝ) ^ μ ≤ (Q : ℝ) ^ μ :=
    pow_le_pow_left₀ hqr.le (by exact_mod_cast hqQ) _
  have hcd : c ≤ d * (Q : ℝ) ^ μ := by
    have := (div_le_iff₀ (pow_pos hqr μ)).mp hdlo
    exact this.trans (mul_le_mul_of_nonneg_left hqpow hd.le)
  have finish (m : ℕ) (hm : 0 < m) (hm2 : (m : ℝ) * d ≤ 2)
      (z : ℤ) (herr : |((m * q : ℕ) : ℝ) * α - z - β| ≤ d) :
      ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ 2 * (Q : ℝ) ^ (μ + 1) / c ∧
        ∃ z : ℤ, |(k : ℝ) * α - z - β| ≤ 1 / ((Q : ℝ) + 1) := by
    refine ⟨m * q, Nat.mul_pos hm hq0, ?_, z, herr.trans hdhi⟩
    apply (le_div_iff₀ hc).mpr
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hcd
      (mul_nonneg hm0 hqr.le) |>.trans
      (show (m : ℝ) * q * (d * (Q : ℝ) ^ μ) ≤
        2 * (Q : ℝ) ^ (μ + 1) from by
          rw [pow_succ]
          have hq : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
          calc
            (m : ℝ) * q * (d * (Q : ℝ) ^ μ) =
                ((m : ℝ) * d) * q * (Q : ℝ) ^ μ := by ring
            _ ≤ 2 * q * (Q : ℝ) ^ μ := by gcongr
            _ ≤ 2 * Q * (Q : ℝ) ^ μ := by gcongr
            _ = 2 * ((Q : ℝ) ^ μ * Q) := by ring)
    simpa only [Nat.cast_mul] using hmul
  by_cases he : 0 ≤ e
  · obtain ⟨m, hm, hm2, herr⟩ := small_step d β hd hd1 hβ0 hβ1
    apply finish m hm hm2 (m * p)
    have heq : d = e := abs_of_nonneg he
    convert herr using 1
    dsimp [e] at heq
    push_cast
    rw [heq]
    congr 1
    ring
  · obtain ⟨m, hm, hm2, herr⟩ :=
      small_step d (1 - β) hd hd1 (by linarith) (by linarith)
    apply finish m hm hm2 (m * p - 1)
    have heq : d = -e := abs_of_neg (lt_of_not_ge he)
    push_cast
    rw [show |(m : ℝ) * q * α - ((m : ℝ) * p - 1) - β| =
      |(m : ℝ) * d - (1 - β)| by
        dsimp [e] at heq
        rw [heq, ← abs_neg]
        congr 1
        ring]
    exact herr

/-- The visit bound is uniform in the starting index and target phase. -/
theorem quantitative_visit_after (α c : ℝ) (μ Q R : ℕ) (hc : 0 < c) (hQ : 0 < Q)
    (lower : ∀ q : ℕ, 0 < q → ∀ p : ℤ,
      c / (q : ℝ) ^ μ ≤ |(q : ℝ) * α - p|)
    (target : ℝ) :
    ∃ k : ℕ, R < k ∧
      (k : ℝ) ≤ R + 2 * (Q : ℝ) ^ (μ + 1) / c ∧
      ∃ z : ℤ, |(k : ℝ) * α - z - target| ≤ 1 / ((Q : ℝ) + 1) := by
  let t := target - (R : ℝ) * α
  obtain ⟨k, hk, hbound, z, herr⟩ := quantitative_visit α c μ Q hc hQ lower
    (Int.fract t) (Int.fract_nonneg _) (Int.fract_lt_one _).le
  refine ⟨R + k, by omega, ?_, z - ⌊t⌋, ?_⟩
  · push_cast
    linarith
  · convert herr using 1
    rw [Int.fract]
    push_cast
    dsimp only [t]
    congr 1
    ring

/-- The same homogeneous Diophantine bound controls proximity to a half integer. -/
theorem half_phase_lower_bound (α c : ℝ) (μ k : ℕ) (hk : 0 < k)
    (lower : ∀ q : ℕ, 0 < q → ∀ p : ℤ,
      c / (q : ℝ) ^ μ ≤ |(q : ℝ) * α - p|) (z : ℤ) :
    c / (2 * ((2 * k : ℕ) : ℝ) ^ μ) ≤ |(k : ℝ) * α - z - 1 / 2| := by
  have h := lower (2 * k) (by omega) (2 * z + 1)
  have he : |((2 * k : ℕ) : ℝ) * α - ((2 * z + 1 : ℤ) : ℝ)| =
      2 * |(k : ℝ) * α - z - 1 / 2| := by
    push_cast
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
    congr 1
    ring
  rw [he] at h
  have : c / (2 * ((2 * k : ℕ) : ℝ) ^ μ) =
      (c / ((2 * k : ℕ) : ℝ) ^ μ) / 2 := by ring
  rw [this]
  linarith

private theorem half_integer_separation (r : ℤ) : (1 / 2 : ℝ) ≤ |(r : ℝ) - 1 / 2| := by
  by_cases hr : r ≤ 0
  · have hr' : (r : ℝ) ≤ 0 := by exact_mod_cast hr
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- An odd-denominator rational grid stays a half mesh away from the half phase. -/
theorem odd_grid_separation (p : ℤ) (q k : ℕ) (hq : Odd q) (hq0 : 0 < q) (z : ℤ) :
    1 / (2 * (q : ℝ)) ≤ |(k : ℝ) * ((p : ℝ) / q) - z - 1 / 2| := by
  obtain ⟨a, ha⟩ := hq
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqeq : (q : ℝ) = a + a + 1 := by
    have h : (q : ℝ) = 2 * a + 1 := by exact_mod_cast ha
    linarith
  have hs := half_integer_separation ((k : ℤ) * p - (q : ℤ) * z - a)
  push_cast at hs
  apply (div_le_iff₀ (by positivity : 0 < 2 * (q : ℝ))).mpr
  have hid : ((k : ℝ) * ((p : ℝ) / q) - z - 1 / 2) * q =
      (k : ℝ) * p - q * z - a - 1 / 2 := by
    field_simp
    nlinarith
  have hs' : (1 / 2 : ℝ) ≤
      |(k : ℝ) * ((p : ℝ) / q) - z - 1 / 2| * q := by
    have hid' := congrArg abs hid
    rw [abs_mul, abs_of_pos hqr] at hid'
    exact hid'.symm ▸ hs
  nlinarith

/-- Every sufficiently good approximation with odd denominator forbids early
visits to the half phase. This supplies the lower-bound subsequence in the note. -/
theorem odd_denominator_obstruction (α : ℝ) (p : ℤ) (q k : ℕ)
    (hq : Odd q) (hq0 : 0 < q) (hk : 4 * k ≤ q)
    (happ : |α - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2) (z : ℤ) :
    1 / (4 * (q : ℝ)) < |(k : ℝ) * α - z - 1 / 2| := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hkk : (4 : ℝ) * k ≤ q := by exact_mod_cast hk
  have hs := odd_grid_separation p q k hq hq0 z
  by_cases hk0 : k = 0
  · subst k
    have h := half_integer_separation (-z)
    push_cast at h
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    simp only [Nat.cast_zero, zero_mul, zero_sub] at *
    apply lt_of_lt_of_le _ h
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
  have herr : |(k : ℝ) * α - (k : ℝ) * ((p : ℝ) / q)| <
      1 / (4 * (q : ℝ)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hkr]
    have he := mul_lt_mul_of_pos_left happ hkpos
    apply he.trans_le
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity : 0 < (q : ℝ) ^ 2)
      (by positivity : 0 < 4 * (q : ℝ))).mpr
    nlinarith
  have htriangle : |(k : ℝ) * ((p : ℝ) / q) - z - 1 / 2| ≤
      |(k : ℝ) * α - z - 1 / 2| +
        |(k : ℝ) * α - (k : ℝ) * ((p : ℝ) / q)| := by
    calc
      _ = |((k : ℝ) * α - z - 1 / 2) -
          ((k : ℝ) * α - (k : ℝ) * ((p : ℝ) / q))| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have hid : 1 / (2 * (q : ℝ)) = 1 / (4 * (q : ℝ)) + 1 / (4 * (q : ℝ)) := by ring
  rw [hid] at hs
  linarith

end LeadingPowerPrefixes
