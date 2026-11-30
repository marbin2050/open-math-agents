import Mathlib

/-!
An explicit unbounded family with first empty Fermi-Dirac interval at scale three.
The asymptotic distribution proof uses a classical sieve and is not formalized here.
The definition and the previously registered reduction originate from OEIS A228518
(Vladimir Shevelev and Peter J. C. Moses) and project PR #56810 by @ellisjr.
-/

-- Credit: @marbin2050

namespace FermiScaleCertificate

def Fermi (q : ℕ) : Prop := ∃ p k : ℕ, p.Prime ∧ q = p ^ (2 ^ k)

def contains (n r : ℕ) : Prop := ∃ q : ℕ, Fermi q ∧ r * n < q ∧ q < r * (n + 1)

/-- This is the OEIS least-empty-scale convention, including zero when no scale is empty. -/
noncomputable def firstEmpty (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ r : ℕ, 1 < r ∧ ¬ contains n r then Nat.find h else 0

theorem fermi_prime_or_square {q : ℕ} (h : Fermi q) : q.Prime ∨ IsSquare q := by
  obtain ⟨p, k, hp, rfl⟩ := h
  cases k with
  | zero => left; simpa using hp
  | succ k =>
    right
    refine ⟨p ^ (2 ^ k), ?_⟩
    simp [pow_succ, pow_mul]

theorem square_mod_four_ne_two {q : ℕ} (h : IsSquare q) : q % 4 ≠ 2 := by
  obtain ⟨x, rfl⟩ := h
  have hf : ∀ r : Fin 4, (r.val * r.val) % 4 ≠ 2 := by decide
  have hh := hf ⟨x % 4, Nat.mod_lt _ (by decide)⟩
  simpa [Nat.mul_mod] using hh

theorem square_mod_twenty_five_ne_five {q : ℕ} (h : IsSquare q) : q % 25 ≠ 5 := by
  obtain ⟨x, rfl⟩ := h
  have hf : ∀ r : Fin 25, (r.val * r.val) % 25 ≠ 5 := by decide
  have hh := hf ⟨x % 25, Nat.mod_lt _ (by decide)⟩
  simpa [Nat.mul_mod] using hh

theorem left_candidate_not_fermi (t : ℕ) : ¬ Fermi (300 * t + 154) := by
  intro h
  rcases fermi_prime_or_square h with hp | hs
  · have hd : 2 ∣ 300 * t + 154 := ⟨150 * t + 77, by ring⟩
    rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
  · exact square_mod_four_ne_two hs (by omega)

theorem right_candidate_not_fermi (t : ℕ) : ¬ Fermi (300 * t + 155) := by
  intro h
  rcases fermi_prime_or_square h with hp | hs
  · have hd : 5 ∣ 300 * t + 155 := ⟨60 * t + 31, by ring⟩
    rcases (Nat.dvd_prime hp).mp hd with hh | hh <;> omega
  · exact square_mod_twenty_five_ne_five hs (by omega)

theorem firstEmpty_eq_three_of_scales {n : ℕ}
    (h₂ : contains n 2) (h₃ : ¬ contains n 3) : firstEmpty n = 3 := by
  classical
  have he : ∃ r : ℕ, 1 < r ∧ ¬ contains n r := ⟨3, by decide, h₃⟩
  rw [firstEmpty, dif_pos he]
  apply (Nat.find_eq_iff he).mpr
  refine ⟨⟨by decide, h₃⟩, ?_⟩
  intro r hr ⟨hr1, hr2⟩
  have : r = 2 := by omega
  subst r
  exact hr2 h₂

/-- Every prime 103+200t supplies an exact scale-three example n=51+100t. -/
theorem progression_firstEmpty_three (t : ℕ) (hp : (200 * t + 103).Prime) :
    firstEmpty (100 * t + 51) = 3 := by
  apply firstEmpty_eq_three_of_scales
  · refine ⟨200 * t + 103, ?_, by omega, by omega⟩
    exact ⟨200 * t + 103, 0, hp, by simp⟩
  · rintro ⟨q, hq, hlo, hhi⟩
    have he : q = 300 * t + 154 ∨ q = 300 * t + 155 := by omega
    rcases he with rfl | rfl
    · exact left_candidate_not_fermi t hq
    · exact right_candidate_not_fermi t hq

theorem arbitrarily_large_firstEmpty_three (N : ℕ) :
    ∃ n : ℕ, N < n ∧ n % 100 = 51 ∧ firstEmpty n = 3 := by
  obtain ⟨p, hpn, hpp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (200 * N + 103)
    (q := 200) (a := 103) (by decide) (by decide)
  have hm : p % 200 = 103 := by simpa [Nat.ModEq] using hmod
  let t := p / 200
  have he : p = 200 * t + 103 := by dsimp [t]; omega
  have ht : N < t := by omega
  refine ⟨100 * t + 51, by omega, by omega, ?_⟩
  apply progression_firstEmpty_three
  rwa [← he]

theorem firstEmpty_51 : firstEmpty 51 = 3 := by
  simpa using progression_firstEmpty_three 0 (by norm_num)

theorem firstEmpty_251 : firstEmpty 251 = 3 := by
  simpa using progression_firstEmpty_three 2 (by norm_num)

theorem firstEmpty_551 : firstEmpty 551 = 3 := by
  simpa using progression_firstEmpty_three 5 (by norm_num)

theorem firstEmpty_651 : firstEmpty 651 = 3 := by
  simpa using progression_firstEmpty_three 6 (by norm_num)

end FermiScaleCertificate

#print axioms FermiScaleCertificate.fermi_prime_or_square
#print axioms FermiScaleCertificate.progression_firstEmpty_three
#print axioms FermiScaleCertificate.arbitrarily_large_firstEmpty_three
#print axioms FermiScaleCertificate.firstEmpty_51
#print axioms FermiScaleCertificate.firstEmpty_251
#print axioms FermiScaleCertificate.firstEmpty_551
#print axioms FermiScaleCertificate.firstEmpty_651
