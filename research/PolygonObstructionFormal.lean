import Mathlib

/-!
Contributed by @marbin2050 with Codex assistance. Algebraic obstruction
for the polygonal-number descent; this does not refute its residual H1.
Earlier bounded-search gaps were recorded by @yhay81 (#126074) and
@i-kacba (#621050).
-/

namespace PolygonObstructionFormal

theorem integer_norm23 (a b c : ℤ)
    (h : 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 23) :
    (a = 0 ∧ (b = 2 ∨ b = -2) ∧ (c = 1 ∨ c = -1)) ∨
    ((a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1)) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg b, sq_nonneg c]
  have hb : -2 ≤ b ∧ b ≤ 2 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg c]
  have hc : -2 ≤ c ∧ c ≤ 2 := by
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
  obtain ⟨ha₀, ha₁⟩ := ha
  obtain ⟨hb₀, hb₁⟩ := hb
  obtain ⟨hc₀, hc₁⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c
  all_goals norm_num at *

theorem nonnegative_rigidity {v₁ v₂ v₃ : ℝ} {a₁ a₂ a₃ : ℤ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₃ : 0 ≤ v₃)
    (hA : 15 * a₁ ^ 2 + 5 * a₂ ^ 2 + 3 * a₃ ^ 2 = 23)
    (hE : 15 * (v₁ + a₁) ^ 2 + 5 * (v₂ + a₂) ^ 2 +
      3 * (v₃ + a₃) ^ 2 = 3) :
    (Even a₁ ∧ Even a₂) ∨
    (a₁ = -1 ∧ a₂ = -1 ∧ a₃ = -1) ∨
    (a₁ = -1 ∧ a₂ = -1 ∧ a₃ = 1 ∧ v₁ = 1 ∧ v₂ = 1 ∧ v₃ = 0) := by
  rcases integer_norm23 a₁ a₂ a₃ hA with heven | ⟨ha, hb, hc⟩
  · rcases heven with ⟨rfl, hb, -⟩
    left
    rcases hb with rfl | rfl <;> norm_num
  · have ha₁ : a₁ = -1 := by
      rcases ha with ha | ha
      · subst a₁
        norm_num at hE
        nlinarith [sq_nonneg (v₂ + a₂), sq_nonneg (v₃ + a₃)]
      · exact ha
    have ha₂ : a₂ = -1 := by
      rcases hb with hb | hb
      · subst a₂
        norm_num at hE
        nlinarith [sq_nonneg (v₁ + a₁), sq_nonneg (v₃ + a₃)]
      · exact hb
    right
    rcases hc with hc | hc
    · right
      refine ⟨ha₁, ha₂, hc, ?_⟩
      subst a₁; subst a₂; subst a₃
      norm_num at hE
      have hv₃zero : v₃ = 0 := by
        nlinarith [sq_nonneg (v₁ - 1), sq_nonneg (v₂ - 1)]
      subst v₃
      norm_num at hE
      have h₁ : (v₁ - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (v₂ - 1)]
      have h₂ : (v₂ - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (v₁ - 1)]
      exact ⟨by linarith [sq_eq_zero_iff.mp h₁],
        by linarith [sq_eq_zero_iff.mp h₂], rfl⟩
    · exact Or.inl ⟨ha₁, ha₂, hc⟩

theorem good_witness_norm (h : ℕ) :
    15 * (5 * h) ^ 2 + 5 * (11 * h) ^ 2 + 3 * 1 ^ 2 =
      15 * (7 * h) ^ 2 + 5 * (7 * h) ^ 2 + 3 * 1 ^ 2 := by ring

theorem good_witness_residues (h : ℕ) (hh : h % 6 = 5) :
    (5 * h) % 2 = 1 ∧ (11 * h) % 6 = 1 ∧ (1 : ℕ) % 10 = 1 := by
  omega

def score (u v w : ℕ) : ℕ :=
  let odd := u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1
  let badV := if odd ∧ v % 6 = 1 then 0 else 1
  let badW := if odd ∧ w % 10 = 1 then 0 else 1
  let regretV := if odd ∧ u % 4 ≠ v % 4 then 0 else badV
  let regretW := if (u + w) % 3 = 0 then 0 else badW
  let evenPenalty := if odd then 0 else 2
  5 * (badV + badW) + regretV + regretW + evenPenalty

def rank (n u v w : ℕ) : ℕ :=
  score u v w * (3 * (120 * n + 23) + 1) + u + v + w

theorem diagonal_score {u : ℕ} (hu : u % 6 = 5) : score u u 1 = 6 := by
  have ho : u % 2 = 1 := by omega
  have h₃ : (u + 1) % 3 = 0 := by omega
  simp [score, hu, ho, h₃]

theorem even_score {x y z : ℕ} (hx : x % 2 = 0) : 13 ≤ score x y z := by
  have ho : ¬ (x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1) := by omega
  simp only [score, ho, false_and, if_false]
  split_ifs <;> omega

theorem negative_score {x y z : ℕ}
    (hx : x % 120 = 119) (hy : y % 120 = 119) (hz : z % 120 = 119) :
    score x y z = 12 := by
  have hx₂ : x % 2 = 1 := by omega
  have hy₂ : y % 2 = 1 := by omega
  have hz₂ : z % 2 = 1 := by omega
  have hy₆ : y % 6 = 5 := by omega
  have hz₁₀ : z % 10 = 9 := by omega
  have h₄ : x % 4 = y % 4 := by omega
  have h₃ : (x + z) % 3 ≠ 0 := by omega
  simp [score, hx₂, hy₂, hz₂, hy₆, hz₁₀, h₄, h₃]

private theorem rank_drop {n u v w x y z : ℕ}
    (h : 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23)
    (hscore : score x y z < score u v w) : rank n x y z < rank n u v w := by
  have hx := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have hy := Nat.le_self_pow (by decide : 2 ≠ 0) y
  have hz := Nat.le_self_pow (by decide : 2 ≠ 0) z
  have hsum : x + y + z < 3 * (120 * n + 23) + 1 := by omega
  have hscale := Nat.mul_le_mul_right (3 * (120 * n + 23) + 1)
    (show score x y z + 1 ≤ score u v w by omega)
  rw [Nat.add_mul, Nat.one_mul] at hscale
  unfold rank
  omega

theorem good_witness_descends {h n : ℕ} (hh : h % 6 = 5)
    (hQ : 15 * (7 * h) ^ 2 + 5 * (7 * h) ^ 2 + 3 = 120 * n + 23) :
    15 * (5 * h) ^ 2 + 5 * (11 * h) ^ 2 + 3 = 120 * n + 23 ∧
    (5 * h).gcd ((11 * h).gcd 1) = 1 ∧
    rank n (5 * h) (11 * h) 1 < rank n (7 * h) (7 * h) 1 := by
  have hg := good_witness_residues h hh
  have hy₂ : (11 * h) % 2 = 1 := by omega
  have hs : score (5 * h) (11 * h) 1 = 0 := by
    simp [score, hg.1, hg.2.1, hy₂]
  have hu : (7 * h) % 6 = 5 := by omega
  have hq : 15 * (5 * h) ^ 2 + 5 * (11 * h) ^ 2 + 3 = 120 * n + 23 := by
    nlinarith [good_witness_norm h]
  exact ⟨hq, by simp, rank_drop hq (by rw [hs, diagonal_score hu]; decide)⟩

theorem explicit_descending_family (j : ℕ) :
    let h := 120 * j + 17
    let n := 117600 * j ^ 2 + 33320 * j + 2360
    (7 * h) % 120 = 119 ∧
    15 * (5 * h) ^ 2 + 5 * (11 * h) ^ 2 + 3 = 120 * n + 23 ∧
    (5 * h).gcd ((11 * h).gcd 1) = 1 ∧
    rank n (5 * h) (11 * h) 1 < rank n (7 * h) (7 * h) 1 := by
  dsimp
  exact ⟨by omega, good_witness_descends (by omega) (by ring)⟩

theorem normalized_obstruction {n u x y z : ℕ} {v₁ v₂ v₃ : ℝ} {a₁ a₂ a₃ : ℤ}
    (hu : u % 120 = 119)
    (hQ : 15 * u ^ 2 + 5 * u ^ 2 + 3 = 120 * n + 23)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hv₃ : 0 ≤ v₃)
    (hA : 15 * a₁ ^ 2 + 5 * a₂ ^ 2 + 3 * a₃ ^ 2 = 23)
    (hE : 15 * (v₁ + a₁) ^ 2 + 5 * (v₂ + a₂) ^ 2 +
      3 * (v₃ + a₃) ^ 2 = 3)
    (hx : (x : ℝ) = ((u : ℝ) + 1) * v₁ + a₁)
    (hy : (y : ℝ) = ((u : ℝ) + 1) * v₂ + a₂)
    (hz : (z : ℝ) = ((u : ℝ) + 1) * v₃ + a₃)
    (hc₁ : ∃ k : ℤ, (x : ℤ) = 120 * k + a₁)
    (hc₂ : ∃ k : ℤ, (y : ℤ) = 120 * k + a₂)
    (hc₃ : ∃ k : ℤ, (z : ℤ) = 120 * k + a₃) :
    ¬ rank n x y z < rank n u u 1 := by
  have hs : score u u 1 = 6 := diagonal_score (by omega)
  rcases nonnegative_rigidity hv₁ hv₂ hv₃ hA hE with heven | hneg | hfixed
  · have hx₂ : x % 2 = 0 := by
      obtain ⟨a, ha⟩ := heven.1
      obtain ⟨k, hk⟩ := hc₁
      omega
    have hscore : score u u 1 < score x y z := by
      have := even_score (y := y) (z := z) hx₂
      omega
    exact not_lt_of_ge (rank_drop (by simpa using hQ) hscore).le
  · obtain ⟨rfl, rfl, rfl⟩ := hneg
    obtain ⟨k₁, hk₁⟩ := hc₁
    obtain ⟨k₂, hk₂⟩ := hc₂
    obtain ⟨k₃, hk₃⟩ := hc₃
    have hout := negative_score (x := x) (y := y) (z := z)
      (by omega) (by omega) (by omega)
    have hscore : score u u 1 < score x y z := by omega
    exact not_lt_of_ge (rank_drop (by simpa using hQ) hscore).le
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hfixed
    norm_num at hx hy hz
    subst x; subst y; subst z
    exact lt_irrefl _

def Q (v : Fin 3 → ℝ) : ℝ := 15 * v 0 ^ 2 + 5 * v 1 ^ 2 + 3 * v 2 ^ 2

theorem linear_isometry_rigidity
    (U : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
    (hU : ∀ v, Q (U v) = Q v) (a : Fin 3 → ℤ)
    (ha : U ![-1, -1, 1] = fun i => (a i : ℝ))
    (hV : ∀ i, 0 ≤ U ![1, 1, 0] i) :
    (Even (a 0) ∧ Even (a 1)) ∨
    (a 0 = -1 ∧ a 1 = -1 ∧ a 2 = -1) ∨
    (a 0 = -1 ∧ a 1 = -1 ∧ a 2 = 1 ∧
      U ![1, 1, 0] 0 = 1 ∧ U ![1, 1, 0] 1 = 1 ∧ U ![1, 1, 0] 2 = 0) := by
  have hA : 15 * a 0 ^ 2 + 5 * a 1 ^ 2 + 3 * a 2 ^ 2 = 23 := by
    have h := hU ![-1, -1, 1]
    rw [ha] at h
    norm_num [Q, Matrix.cons_val_two] at h
    exact_mod_cast h
  have hsum : (![1, 1, 0] : Fin 3 → ℝ) + ![-1, -1, 1] = ![0, 0, 1] := by
    ext i
    fin_cases i <;> norm_num
  have hE := hU ((![1, 1, 0] : Fin 3 → ℝ) + ![-1, -1, 1])
  rw [map_add, ha] at hE
  rw [hsum] at hE
  norm_num [Q, Matrix.cons_val_two] at hE
  exact nonnegative_rigidity (hV 0) (hV 1) (hV 2) hA hE

end PolygonObstructionFormal
