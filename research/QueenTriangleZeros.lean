import Mathlib

/-!
Checked structural and arithmetic cores for the A286297 investigation.
The companion mathematical note proves the actual triangle's invariant
and finite counting hypotheses. This module does not claim their complete
formal connection to the upstream `fill`/`V` construction.
-/

namespace QueenTriangleZeros

def Available (Q : Finset (ℕ × ℤ)) (r : ℕ) (c : ℤ) : Prop :=
  ∀ p ∈ Q, c ≠ p.2 ∧ (r : ℤ)+c ≠ (p.1 : ℤ)+p.2 ∧
    (r : ℤ)-c ≠ (p.1 : ℤ)-p.2

theorem next_negative_in_row (r k : ℕ) (h : k+1 ≤ r) :
    -(r : ℤ) ≤ -(k : ℤ)-1 ∧ -(k : ℤ)-1 < 0 := by omega

/-- Under the no-gap invariant, the sole possible available negative
cell is -k-1, and its only possible blocker is its x diagonal. -/
theorem unique_negative_available (Q : Finset (ℕ × ℤ)) (r k : ℕ)
    (hbefore : ∀ p ∈ Q, p.1 < r)
    (hcols : ∀ c : ℤ, c < 0 →
      ((∃ s : ℕ, (s,c) ∈ Q) ↔ -(k : ℤ) ≤ c))
    (hcover : ∀ x : ℤ, 0 ≤ x → x < (r : ℤ)-k-1 →
      ∃ p ∈ Q, (p.1 : ℤ)+p.2 = x)
    (c : ℤ) (hc : -(r : ℤ) ≤ c ∧ c < 0) :
    Available Q r c ↔ c = -(k : ℤ)-1 ∧
      ¬ ∃ p ∈ Q, (p.1 : ℤ)+p.2 = (r : ℤ)-k-1 := by
  constructor
  · intro h
    have hclt : ¬ -(k : ℤ) ≤ c := by
      intro hle
      obtain ⟨s, hs⟩ := (hcols c hc.2).mpr hle
      exact (h (s,c) hs).1 rfl
    have hcle : c ≤ -(k : ℤ)-1 := by omega
    have hcge : -(k : ℤ)-1 ≤ c := by
      by_contra hh
      obtain ⟨p, hp, hpx⟩ := hcover ((r : ℤ)+c) (by omega) (by omega)
      exact (h p hp).2.1 hpx.symm
    have hce : c = -(k : ℤ)-1 := le_antisymm hcle hcge
    refine ⟨hce, ?_⟩
    rintro ⟨p, hp, hpx⟩
    apply (h p hp).2.1
    omega
  · rintro ⟨rfl, hx⟩ p hp
    have hmin : -(k : ℤ) ≤ p.2 := by
      by_cases hn : p.2 < 0
      · exact (hcols p.2 hn).mp ⟨p.1, by simpa using hp⟩
      · omega
    have hrow := hbefore p hp
    refine ⟨by omega, ?_, by omega⟩
    intro he
    apply hx
    exact ⟨p, hp, by omega⟩

private lemma sum_fin_indices (m : ℕ) :
    2*(∑ i : Fin m, (i.val : ℤ)) = (m : ℤ)*((m : ℤ)-1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma square_excess_le {x i N : ℤ} (hlo : i ≤ x) (hhi : x+i ≤ 3*N) :
    x^2-i^2 ≤ 3*N*(x-i) := by
  have hp := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  nlinarith

/-- The geometric upper-moment calculation for independently sorted x/y
diagonals. Their two aggregate identities, and the row bounds, are explicit
hypotheses: no construction of these lists from `V` is assumed silently. -/
theorem upper_moment_of_sorted_diagonals (N H m : ℕ) (hm : m+H = N)
    (x y row col : Fin m → ℤ)
    (hxlo : ∀ i, (i.val : ℤ) ≤ x i) (hylo : ∀ i, (i.val : ℤ) ≤ y i)
    (hxhi : ∀ i, x i ≤ 2*(N : ℤ)) (hyhi : ∀ i, y i ≤ 2*(N : ℤ))
    (hlinear : (∑ i, x i)+(∑ i, y i) = 2*(∑ i, row i))
    (hquadratic : (∑ i, (x i)^2)+(∑ i, (y i)^2) =
      2*(∑ i, (row i)^2)+2*(∑ i, (col i)^2))
    (hrowSum : 2*(∑ i, row i) ≤ (N : ℤ)*((N : ℤ)-1))
    (hrowSquares : (∑ i : Fin m, (i.val : ℤ)^2) ≤ ∑ i, (row i)^2) :
    2*(∑ i, (col i)^2) ≤ 6*(N : ℤ)^2*H := by
  let D : ℤ := ∑ i, (x i+y i-2*(i.val : ℤ))
  have hDformula : D = (∑ i, x i)+(∑ i, y i)-2*(∑ i : Fin m, (i.val : ℤ)) := by
    simp [D, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hmZ : (m : ℤ)+H = N := by exact_mod_cast hm
  have hmdef : (m : ℤ) = (N : ℤ)-H := by omega
  have hidx := sum_fin_indices m
  rw [hmdef] at hidx
  have hD : D ≤ 2*(N : ℤ)*H := by
    rw [hDformula]
    nlinarith [sq_nonneg (H : ℤ)]
  have hpoint (i : Fin m) :
      (x i)^2+(y i)^2-2*(i.val : ℤ)^2 ≤
        3*(N : ℤ)*(x i+y i-2*(i.val : ℤ)) := by
    have hi : (i.val : ℤ) ≤ N := by
      have h := i.isLt
      omega
    have hx := square_excess_le (hxlo i) (show x i+(i.val : ℤ) ≤ 3*N by linarith [hxhi i])
    have hy := square_excess_le (hylo i) (show y i+(i.val : ℤ) ≤ 3*N by linarith [hyhi i])
    nlinarith
  have hQ : (∑ i, (x i)^2)+(∑ i, (y i)^2)-2*(∑ i : Fin m, (i.val : ℤ)^2) ≤
      3*(N : ℤ)*D := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
    rw [← Finset.mul_sum] at h
    change (∑ i : Fin m, ((x i)^2+(y i)^2-2*(i.val : ℤ)^2)) ≤ 3*(N : ℤ)*D at h
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] using h
  calc
    2*(∑ i, (col i)^2) ≤
        (∑ i, (x i)^2)+(∑ i, (y i)^2)-2*(∑ i : Fin m, (i.val : ℤ)^2) := by
      nlinarith
    _ ≤ 3*(N : ℤ)*D := hQ
    _ ≤ 3*(N : ℤ)*(2*(N : ℤ)*H) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = 6*(N : ℤ)^2*H := by ring

/-- Either signed-column count has this bound once its blocker count
H≤2L+v+1 and the missing-row estimate have been established. -/
theorem signed_column_bound {N H L v : ℝ} (hN : 0 ≤ N)
    (hholes : N^2-1 ≤ 39*N*H) (hblock : H ≤ 2*L+v+1) :
    N^2-1 ≤ 78*N*L+39*N*(v+1) := by
  calc
    N^2-1 ≤ 39*N*H := hholes
    _ ≤ 39*N*(2*L+v+1) := mul_le_mul_of_nonneg_left hblock (by positivity)
    _ = 78*N*L+39*N*(v+1) := by ring

/-- For N=39j+1 the invariant H≤k+1 forces k≥j. -/
theorem zero_count_by_linear_row (j k H : ℕ) (hj : 0 < j) (hcover : H ≤ k+1)
    (hmoment : (39*j+1)^2 ≤ 39*(39*j+1)*H+1) : j ≤ k := by
  by_contra hk
  have hHj : H ≤ j := by omega
  have hp := Nat.mul_le_mul_left (39*(39*j+1)) hHj
  nlinarith

end QueenTriangleZeros
