import FormalConjectures.OEIS.«120424»

/-!
Quantitative terminal-run structure for the exact official half-Fibonacci sequence.
The even-run halving proof adapts the argument of @jh005479-sudo,
research/A120424Blocks.lean, commit ef4c2d9017eceb665089444ed8d9483320ab6281,
which credits @bepolabs, @KoaOkano and @Pockenauer-AI for earlier structure.
The new conclusions here are terminal value ratios, quadratic checkpoint indices,
and the resulting unconditional lower bound. No parity-density assumption is used.
-/
namespace HalfFibLocal
open OeisA120424

lemma f_bounds (x : ℕ) : f x ≤ x ∧ x ≤ 2 * f x := by
  unfold f
  split <;> omega

lemma pair_lower (i : ℕ) : 3 ≤ a (i+1) ∧ 3 ≤ a (i+2) := by
  induction i with
  | zero => decide
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    change 3 ≤ f (a (i+2)) + f (a (i+1))
    unfold f
    split <;> split <;> omega

lemma transformed_lower_ratio (n : ℕ) : f (a n) ≤ 2 * f (a (n+1)) := by
  cases n with
  | zero => decide
  | succ n =>
    change f (a (n+1)) ≤ 2 * f (f (a (n+1)) + f (a n))
    have := (f_bounds (f (a (n+1)) + f (a n))).2
    omega

lemma transformed_upper_ratio (n : ℕ) : f (a (n+1)) ≤ 3 * f (a n) := by
  cases n with
  | zero => decide
  | succ n =>
    change f (f (a (n+1)) + f (a n)) ≤ 3 * f (a (n+1))
    have := (f_bounds (f (a (n+1)) + f (a n))).1
    have := transformed_lower_ratio n
    omega

lemma min_le_f_sum (x y : ℕ) : min x y ≤ f (x+y) := by
  have := min_le_left x y
  have := min_le_right x y
  unfold f
  split <;> omega

lemma transformed_min_mono :
    Monotone (fun n => min (f (a n)) (f (a (n+1)))) := by
  apply monotone_nat_of_le_succ
  intro n
  change min (f (a n)) (f (a (n+1))) ≤
    min (f (a (n+1))) (f (f (a (n+1)) + f (a n)))
  exact le_min (min_le_right _ _) (by
    simpa only [Nat.add_comm] using min_le_f_sum (f (a n)) (f (a (n+1))))

/- Every multiple-of-four term lies in the same terminal cone. -/
lemma terminal_cone (i : ℕ) (hi : a i % 4 = 0) :
    ∃ u : ℕ, 0 < u ∧ a i = 4*u ∧
      3*u < a (i+1) ∧ a (i+1) ≤ 5*u := by
  cases i with
  | zero => norm_num [a] at hi
  | succ i =>
    cases i with
    | zero => norm_num [a] at hi
    | succ k =>
      change a (k+2) % 4 = 0 at hi
      change ∃ u : ℕ, 0 < u ∧ a (k+2) = 4*u ∧
        3*u < a (k+3) ∧ a (k+3) ≤ 5*u
      obtain ⟨u, hu⟩ : 4 ∣ a (k+2) := Nat.dvd_of_mod_eq_zero hi
      have hpos : 3 ≤ a (k+2) := (pair_lower (k+1)).1
      have hup : 0 < u := by omega
      have he : 4*u = f (a (k+1)) + f (a k) := by rw [← hu]; rfl
      have hfE : f (a (k+2)) = 2*u := by
        rw [hu]
        unfold f
        rw [if_pos (by omega)]
        omega
      have hy : a (k+3) = 2*u + f (a (k+1)) := by
        change f (a (k+2)) + f (a (k+1)) = _
        rw [hfE]
      have hlow := transformed_lower_ratio k
      have hhigh := transformed_upper_ratio k
      exact ⟨u, hup, hu, by omega, by omega⟩

/- Averaging preserves x+2y until the first odd endpoint. -/
lemma even_run_transfer (v i d : ℕ) (hd : d % 2 = 1)
    (he : a i % 2 = 0) (hmod : (a i + 2*a (i+1)) % 4 = 2)
    (hg : a i = a (i+1) + 2^v*d ∨ a (i+1) = a i + 2^v*d) :
    a (i+v) % 4 = 0 ∧ a (i+v+1) % 2 = 1 ∧
    (a (i+v) = a (i+v+1)+d ∨ a (i+v+1) = a (i+v)+d) ∧
    a (i+v) + 2*a (i+v+1) = a i + 2*a (i+1) := by
  induction v generalizing i with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul] at *
    have hy : a (i+1) % 2 = 1 := by rcases hg with h | h <;> omega
    exact ⟨by omega, hy, hg, by trivial⟩
  | succ v ih =>
    have hg' : a i = a (i+1) + 2*(2^v*d) ∨ a (i+1) = a i + 2*(2^v*d) := by
      simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hg
    have ey : a (i+1) % 2 = 0 := by rcases hg' with h | h <;> omega
    have next : a (i+2) = a (i+1)/2 + a i/2 := by
      change f (a (i+1)) + f (a i) = _
      simp only [f, ey, he, if_true]
    have inv : (a (i+1) + 2*a (i+2)) % 4 = 2 := by omega
    have ng : a (i+1) = a (i+2)+2^v*d ∨ a (i+2) = a (i+1)+2^v*d := by
      rcases hg' with h | h
      · right; omega
      · left; omega
    obtain ⟨hE, hY, hgap, hP⟩ := ih (i+1) ey inv ng
    rw [show i+(v+1) = (i+1)+v by omega]
    change a ((i+1)+v) + 2*a ((i+1)+v+1) = a (i+1) + 2*a (i+2) at hP
    exact ⟨hE, hY, hgap, hP.trans (by omega)⟩

/- A terminal even value more than doubles and less than quadruples at the next return. -/
set_option maxHeartbeats 600000 in
theorem next_terminal_growth (i : ℕ)
    (hi : a i % 4 = 0) (hodd : a (i+1) % 2 = 1) :
    ∃ v d : ℕ, 0 < d ∧ d % 2 = 1 ∧ a i = 4*(2^v*d) ∧
      a (i+3+v) % 4 = 0 ∧ a (i+3+v+1) % 2 = 1 ∧
      2*a i < a (i+3+v) ∧ a (i+3+v) < 4*a i := by
  obtain ⟨u, hup, hu, hylo, hyhi⟩ := terminal_cone i hi
  obtain ⟨v, d, hdodd, hud⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt hup)
  have hd : d % 2 = 1 := Nat.odd_iff.mp hdodd
  have hdp : 0 < d := by omega
  have hpow : 0 < (2 : ℕ)^v := by positivity
  have hdu : d ≤ u := by nlinarith
  let y := a (i+1)
  have raw (j : ℕ) : a (j+2) = f (a (j+1)) + f (a j) := rfl
  have h2 : a (i+2) = y+2*u := by
    rw [raw]
    change f y + f (a i) = _
    unfold f
    rw [if_neg (by omega), if_pos (by omega)]
    omega
  have h3 : a (i+3) = 2*y+2*u := by
    rw [raw (i+1), h2]
    change f (y+2*u) + f y = _
    unfold f
    rw [if_neg (by omega), if_neg (by omega)]
    omega
  have h4 : a (i+4) = 2*y+3*u := by
    rw [raw (i+2), h3, h2]
    unfold f
    rw [if_pos (by omega), if_neg (by omega)]
    omega
  have initial : a (i+3) = a (i+4)+2^v*d ∨ a (i+4) = a (i+3)+2^v*d := by
    right
    omega
  obtain ⟨hE, hY, hgap, hP⟩ := even_run_transfer v (i+3) d hd
    (by omega) (by change (a (i+3) + 2*a (i+4)) % 4 = 2; omega) initial
  change a (i+3+v) + 2*a (i+3+v+1) = a (i+3) + 2*a (i+4) at hP
  have hcon : a (i+3+v) + 2*a (i+3+v+1) = 6*y+8*u := by omega
  refine ⟨v, d, hdp, hd, by omega, hE, hY, ?_, ?_⟩
  · rcases hgap with h | h <;> dsimp [y] at * <;> omega
  · rcases hgap with h | h <;> dsimp [y] at * <;> omega

/- Exponential terminal values occur by quadratic indices. -/
set_option maxHeartbeats 600000 in
theorem terminal_checkpoints (k : ℕ) :
    ∃ i : ℕ, i ≤ (k+1)^2+1 ∧ a i % 4 = 0 ∧ a (i+1) % 2 = 1 ∧
      2^(k+2) ≤ a i ∧ a i ≤ 4^(k+1) := by
  induction k with
  | zero => exact ⟨2, by decide, by decide, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨i, hi, h4, ho, hlo, hhi⟩ := ih
    obtain ⟨v, d, hdp, _, heq, h4', ho', hglo, hghi⟩ := next_terminal_growth i h4 ho
    have hvpow : 2^(v+2) ≤ a i := by
      have hle : 2^v ≤ 2^v*d := Nat.le_mul_of_pos_right _ hdp
      rw [heq, pow_add]
      norm_num
      omega
    have h4pow : (4 : ℕ)^(k+1) = 2^(2*(k+1)) := by rw [pow_mul]; norm_num
    have hv : v ≤ 2*k := by
      by_contra hn
      have hlt : (2 : ℕ)^(2*(k+1)) < 2^(v+2) :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
      omega
    refine ⟨i+3+v, by nlinarith, h4', ho', ?_, ?_⟩
    · have hp : (2 : ℕ)^(k+1+2) = 2*2^(k+2) := by
        rw [show k+1+2 = (k+2)+1 by omega, pow_succ]
        ring
      rw [hp]
      omega
    · have hp : (4 : ℕ)^(k+1+1) = 4*4^(k+1) := by rw [pow_succ]; ring
      rw [hp]
      omega

/- Unconditional stretched-exponential lower bound, with an elementary integer formulation. -/
set_option maxHeartbeats 600000 in
theorem unconditional_growth (m n : ℕ) (hn : m^2+1 ≤ n) : 2^m ≤ a n := by
  cases m with
  | zero =>
    have hpos := pair_lower (n-1)
    have heq : n-1+1 = n := by omega
    rw [heq] at hpos
    norm_num
    omega
  | succ k =>
    obtain ⟨i, hi, h4, ho, hlow, _⟩ := terminal_checkpoints k
    have hin : i ≤ n := by omega
    obtain ⟨u, _, hu, hylow, _⟩ := terminal_cone i h4
    have hfE : f (a i) = 2*u := by
      rw [hu]
      unfold f
      rw [if_pos (by omega)]
      omega
    have hfY : f (a (i+1)) = a (i+1) := if_neg (by omega)
    have hmin := transformed_min_mono hin
    change min (f (a i)) (f (a (i+1))) ≤ min (f (a n)) (f (a (n+1))) at hmin
    rw [hfE, hfY, min_eq_left (by omega : 2*u ≤ a (i+1))] at hmin
    have hminle := min_le_left (f (a n)) (f (a (n+1)))
    have hfa := (f_bounds (a n)).1
    have hp : (2 : ℕ)^(k+2) = 2*2^(k+1) := by
      rw [show k+2 = (k+1)+1 by omega, pow_succ]
      ring
    rw [hp, hu] at hlow
    omega

/- A power-of-two occurrence of exponent k has a quadratic index bound. -/
theorem power_index_bound (n k : ℕ) (hk : a n = 2^k) : n ≤ (k+1)^2 := by
  by_contra hn
  have hg := unconditional_growth (k+1) n (by omega)
  rw [hk, pow_succ] at hg
  have hp : 0 < (2 : ℕ)^k := by positivity
  omega

/- Consecutive terminal return values cannot both be powers of two. -/
theorem next_terminal_not_power (i : ℕ) (hi : a i % 4 = 0)
    (ho : a (i+1) % 2 = 1) (hp : ∃ k : ℕ, a i = 2^k) :
    ∃ v : ℕ, a (i+3+v) % 4 = 0 ∧ a (i+3+v+1) % 2 = 1 ∧
      ¬ ∃ k : ℕ, a (i+3+v) = 2^k := by
  obtain ⟨v, _, _, _, _, h4, hodd, hlo, hhi⟩ := next_terminal_growth i hi ho
  refine ⟨v, h4, hodd, ?_⟩
  rintro ⟨l, hl⟩
  obtain ⟨k, hk⟩ := hp
  have hlow : (2 : ℕ)^(k+1) < 2^l := by simpa [pow_succ, Nat.mul_comm, hk, hl] using hlo
  have hhigh : (2 : ℕ)^l < 2^(k+2) := by simpa [pow_add, hk, hl, Nat.mul_comm] using hhi
  have hkl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlow
  have hlk := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hhigh
  omega

end HalfFibLocal
