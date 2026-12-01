import Mathlib

/-!
Every fixed positive index occurs as the least prime-producing index for
arbitrarily large n in the plus-sign problem of Zhi-Wei Sun, Conjecture
1.3(i), arXiv:1312.1166. Contributed by @marbin2050 with Codex assistance.
The argument uses classical Dirichlet theory and elementary congruences;
no priority claim or resolution of the universal existence conjecture.
-/

namespace PrimeShiftOccurrences

private lemma offset_gap {j k : ℕ} (hj : 0 < j) (hjk : j < k) :
    j + 2 ^ j + 3 ≤ k + 2 ^ k := by
  have h2j : (2 : ℕ) ^ 1 ≤ 2 ^ j :=
    pow_le_pow_right' (by decide) (by omega)
  have hstep : (2 : ℕ) ^ (j + 1) ≤ 2 ^ k :=
    pow_le_pow_right' (by decide) (by omega)
  rw [pow_one] at h2j
  rw [pow_succ] at hstep
  omega

/-- Every fixed positive index is the exact first success above any bound. -/
theorem arbitrarily_large_first_index (k : ℕ) (hk : 0 < k) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ k < n ∧ (n + k + 2 ^ k).Prime ∧
      ∀ j : ℕ, 0 < j → j < k → ¬ (n + j + 2 ^ j).Prime := by
  let D := k + 2 ^ k
  let M := D.factorial
  obtain ⟨p, hpgt, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (B + k + 2 * D)
      (q := M) (a := 1) (Nat.factorial_ne_zero D) (by simp)
  have hpD : D ≤ p := by omega
  let n := p - D
  have hnp : n + D = p := Nat.sub_add_cancel hpD
  have hM : M ∣ p - 1 :=
    (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp hmod.symm
  refine ⟨n, by omega, by omega, ?_, ?_⟩
  · have hn : n + k + 2 ^ k = p := by dsimp [D] at hnp; omega
    rwa [hn]
  · intro j hj hjk
    have hgap : j + 2 ^ j + 3 ≤ D := offset_gap hj hjk
    let m := D - (j + 2 ^ j) - 1
    have hm : 2 ≤ m := by dsimp [m]; omega
    have hmD : m ≤ D := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
    have hmM : m ∣ M := Nat.dvd_factorial (by omega) hmD
    have hmp : m ∣ p - 1 := hmM.trans hM
    have heq : p - 1 - m = n + j + 2 ^ j := by dsimp [m]; omega
    have hdvd : m ∣ n + j + 2 ^ j := by
      rw [← heq]
      exact Nat.dvd_sub hmp (dvd_refl m)
    exact Nat.not_prime_of_dvd_of_lt hdvd hm (by omega)

/-- The same witnesses can be required to lie in the official large-n range. -/
theorem arbitrarily_large_first_index_tail (k : ℕ) (hk : 0 < k) (B : ℕ) :
    ∃ n : ℕ, B < n ∧ 3 < n ∧ 73 < n ∧ k < n ∧
      (n + k + 2 ^ k).Prime ∧
      ∀ j : ℕ, 0 < j → j < k → ¬ (n + j + 2 ^ j).Prime := by
  obtain ⟨n, hn, hkn, hp, hearly⟩ := arbitrarily_large_first_index k hk (max B 73)
  exact ⟨n, by omega, by omega, by omega, hkn, hp, hearly⟩

/-- No fixed finite search ceiling suffices, even among these successful inputs. -/
theorem arbitrarily_large_first_above (K B : ℕ) :
    ∃ n : ℕ, B < n ∧ K + 1 < n ∧ (n + (K + 1) + 2 ^ (K + 1)).Prime ∧
      ∀ j : ℕ, 0 < j → j ≤ K → ¬ (n + j + 2 ^ j).Prime := by
  obtain ⟨n, hn, hkn, hp, hearly⟩ :=
    arbitrarily_large_first_index (K + 1) (by omega) B
  exact ⟨n, hn, hkn, hp, fun j hj hjK => hearly j hj (by omega)⟩

end PrimeShiftOccurrences
