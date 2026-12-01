import Mathlib

/-!
# Integer-column moments and a conditional hole bound

These are abstract finite inequalities for the A286297 investigation.
Strictly increasing integer columns have second moment at least
`m * (m^2 - 1) / 12`. Together with the explicitly assumed upper moment
estimate, this gives `N^2 - 1 ≤ 39*N*H`, where `m + H = N`.
No assertion identifying these columns with a queen placement, or proving
its upper moment estimate from nonattacking geometry, is included here.
-/

namespace QueenTriangleMoments

/-- Distinct increasing integer values separate at least as fast as indices. -/
theorem index_distance_le {m : ℕ} (c : Fin m → ℤ) (hc : StrictMono c)
    (i j : Fin m) (hij : i ≤ j) :
    (j.val : ℤ) - i.val ≤ c j - c i := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hmono : Monotone (fun k : Fin (m + 1) => c k - (k.val : ℤ)) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro k
      have h := hc k.castSucc_lt_succ
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      omega
    have h := hmono hij
    change c i - (i.val : ℤ) ≤ c j - (j.val : ℤ) at h
    omega

private theorem index_square_distance_le {m : ℕ}
    (c : Fin m → ℤ) (hc : StrictMono c) (i j : Fin m) :
    ((i.val : ℤ) - j.val)^2 ≤ (c i - c j)^2 := by
  rcases le_total i j with hij | hji
  · have hd := index_distance_le c hc i j hij
    have hi : (i.val : ℤ) ≤ j.val := by exact_mod_cast hij
    have hp : 0 ≤ c j - c i := by omega
    have hs := (sq_le_sq₀ (by omega : 0 ≤ (j.val : ℤ) - i.val) hp).mpr hd
    nlinarith
  · have hd := index_distance_le c hc j i hji
    have hi : (j.val : ℤ) ≤ i.val := by exact_mod_cast hji
    have hp : 0 ≤ c i - c j := by omega
    exact (sq_le_sq₀ (by omega : 0 ≤ (i.val : ℤ) - j.val) hp).mpr hd

private theorem sum_indices (m : ℕ) :
    2 * (∑ i : Fin m, (i.val : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem sum_index_squares (m : ℕ) :
    6 * (∑ i : Fin m, (i.val : ℤ)^2) =
      (m : ℤ) * ((m : ℤ) - 1) * (2*(m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem sum_centered_index_squares (m : ℕ) :
    3 * (∑ i : Fin m, (2*(i.val : ℤ) - ((m : ℤ)-1))^2) =
      (m : ℤ) * ((m : ℤ)^2 - 1) := by
  have hlin := sum_indices m
  have hsq := sum_index_squares m
  have hexpand : (∑ i : Fin m, (2*(i.val : ℤ) - ((m : ℤ)-1))^2) =
      4 * (∑ i : Fin m, (i.val : ℤ)^2) -
      4 * ((m : ℤ)-1) * (∑ i : Fin m, (i.val : ℤ)) +
      (m : ℤ) * ((m : ℤ)-1)^2 := by
    simp_rw [show ∀ i : Fin m,
      (2*(i.val : ℤ) - ((m : ℤ)-1))^2 =
      4*(i.val : ℤ)^2 - (4*((m : ℤ)-1))*(i.val : ℤ) + ((m : ℤ)-1)^2
      from fun i => by ring]
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  nlinarith [hexpand]

/-- A sharp real-valued lower bound for the second moment of any increasing
integer column, without any assumption about its mean or its signs. -/
theorem sorted_second_moment {m : ℕ} (c : Fin m → ℤ) (hc : StrictMono c) :
    (m : ℤ) * ((m : ℤ)^2 - 1) ≤ 12 * (∑ i : Fin m, (c i)^2) := by
  have hpoint (i : Fin m) :
      (2*(i.val : ℤ) - ((m : ℤ)-1))^2 ≤ 2*((c i)^2 + (c i.rev)^2) := by
    have hd := index_square_distance_le c hc i i.rev
    have hv : (i.rev.val : ℤ) = (m : ℤ) - 1 - i.val := by
      have hi := i.isLt
      simp only [Fin.val_rev]
      omega
    rw [hv] at hd
    nlinarith [sq_nonneg (c i + c i.rev)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  have hrev : (∑ i : Fin m, (c i.rev)^2) = ∑ i : Fin m, (c i)^2 := by
    exact Equiv.sum_comp Fin.revPerm (fun i : Fin m => (c i)^2)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, hrev] at hsum
  have hcenter := sum_centered_index_squares m
  omega

/-- Pure arithmetic conversion of the two moment estimates into a hole bound. -/
theorem hole_bound_of_moment_bounds (N H m : ℕ) (S : ℤ)
    (hN : 0 < N) (hm : m + H = N)
    (hlower : (m : ℤ) * ((m : ℤ)^2 - 1) ≤ 12*S)
    (hupper : 2*S ≤ 6*(N : ℤ)^2*H) :
    N^2 - 1 ≤ 39*N*H := by
  have hmZ : (m : ℤ) + H = N := by exact_mod_cast hm
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  have hmz : (0 : ℤ) ≤ m := by positivity
  have hHz : (0 : ℤ) ≤ H := by positivity
  have hexpand : (N : ℤ)*((N : ℤ)^2-1) ≤
      (m : ℤ)*((m : ℤ)^2-1) + 3*(N : ℤ)^2*H := by
    rw [← hmZ]
    nlinarith [mul_nonneg hmz (sq_nonneg (H : ℤ)),
      mul_nonneg hHz (sq_nonneg (H : ℤ))]
  have hprod : (N : ℤ)*((N : ℤ)^2-1) ≤ (N : ℤ)*(39*(N : ℤ)*H) := by
    nlinarith [hlower, hupper, hexpand]
  have hfinal : (N : ℤ)^2 - 1 ≤ 39*(N : ℤ)*H := (mul_le_mul_iff_right₀ hNz).mp hprod
  have hcast : N^2 ≤ 39*N*H + 1 := by
    have : (N : ℤ)^2 ≤ 39*(N : ℤ)*H+1 := by omega
    exact_mod_cast this
  omega

/-- The conditional finite-column estimate used by the density argument. -/
theorem hole_bound_of_sorted_column (N H m : ℕ)
    (hN : 0 < N) (hm : m + H = N)
    (c : Fin m → ℤ) (hc : StrictMono c)
    (hupper : 2*(∑ i : Fin m, (c i)^2) ≤ 6*(N : ℤ)^2*H) :
    N^2 - 1 ≤ 39*N*H :=
  hole_bound_of_moment_bounds N H m _ hN hm (sorted_second_moment c hc) hupper

end QueenTriangleMoments
