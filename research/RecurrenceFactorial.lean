import OMAReductions.R_oeis_a056921_R1

/-!
An integral factorial expansion for the signed recurrence underlying A056921.
The upstream sequence and signed-recurrence bridge are by @mrsirrisrm.
The factorial expansion is recorded for the related signed sequence
https://oeis.org/A121965 (Michael Somos, January 28, 2014); the identities
below are proved independently in Lean.
-/

namespace RecurrenceFactorial

def coeff (N k : ℕ) : ℕ := ((N-k).choose k)^2 * (N-2*k).factorial

lemma coeff_zero_of_lt {N k : ℕ} (h : N < 2*k) : coeff N k = 0 := by
  have hk : N-k < k := by omega
  simp [coeff, Nat.choose_eq_zero_of_lt hk]

@[simp] lemma coeff_zero_right (N : ℕ) : coeff N 0 = N.factorial := by
  simp [coeff]

lemma coeff_step (n k : ℕ) :
    coeff (n+2) (k+1) = (n+2)*coeff (n+1) (k+1) + coeff n k := by
  by_cases hlt : n < 2*k
  · rw [coeff_zero_of_lt (by omega : n+2 < 2*(k+1)),
      coeff_zero_of_lt (by omega : n+1 < 2*(k+1)), coeff_zero_of_lt hlt]
    simp
  by_cases he : n = 2*k
  · subst n
    rw [coeff_zero_of_lt (by omega : 2*k+1 < 2*(k+1))]
    have h1 : 2*k+2-(k+1) = k+1 := by omega
    have h2 : 2*k+2-2*(k+1) = 0 := by omega
    have h3 : 2*k-k = k := by omega
    simp [coeff, h1, h2, h3]
  obtain ⟨m, rfl⟩ : ∃ m, n = 2*k+m+1 := ⟨n-2*k-1, by omega⟩
  have hs1 : 2*k+m+1+2-(k+1) = k+m+2 := by omega
  have hs2 : 2*k+m+1+2-2*(k+1) = m+1 := by omega
  have hs3 : 2*k+m+1+1-(k+1) = k+m+1 := by omega
  have hs4 : 2*k+m+1+1-2*(k+1) = m := by omega
  have hs5 : 2*k+m+1-k = k+m+1 := by omega
  have hs6 : 2*k+m+1-2*k = m+1 := by omega
  simp only [coeff, hs1, hs2, hs3, hs4, hs5, hs6,
    show k+m+2 = (k+m+1)+1 by omega, Nat.factorial_succ]
  rw [Nat.choose_succ_succ' (k+m+1) k]
  have hc := Nat.choose_succ_right_eq (k+m+1) k
  rw [show k+m+1-k = m+1 by omega] at hc
  have hh := congrArg (fun z => 2 * (k+m+1).choose (k+1) * m.factorial * z) hc
  nlinarith

def expansion (N : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (N+1), (-1 : ℤ)^k * coeff N k

lemma expansion_succ (n : ℕ) :
    expansion (n+1) = ((n+1).factorial : ℤ) +
      ∑ k ∈ Finset.range (n+1), (-1 : ℤ)^(k+1) * coeff (n+1) (k+1) := by
  unfold expansion
  rw [Finset.sum_range_succ']
  simp
  ring

lemma expansion_step (n : ℕ) :
    expansion (n+2) = (n+2 : ℤ)*expansion (n+1) - expansion n := by
  have hdrop : (∑ k ∈ Finset.range (n+2), (-1 : ℤ)^(k+1) * coeff (n+2) (k+1)) =
      ∑ k ∈ Finset.range (n+1), (-1 : ℤ)^(k+1) * coeff (n+2) (k+1) := by
    rw [Finset.sum_range_succ]
    rw [coeff_zero_of_lt (by omega : n+2 < 2*(n+1+1))]
    simp
  have hs : (∑ k ∈ Finset.range (n+1), (-1 : ℤ)^(k+1) * coeff (n+2) (k+1)) =
      (n+2 : ℤ)*(∑ k ∈ Finset.range (n+1), (-1 : ℤ)^(k+1) * coeff (n+1) (k+1)) -
        ∑ k ∈ Finset.range (n+1), (-1 : ℤ)^k * coeff n k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff_step]
    push_cast
    rw [pow_succ]
    ring
  rw [expansion_succ (n+1), expansion_succ n, hdrop, hs]
  simp only [Nat.factorial_succ, Nat.cast_mul]
  unfold expansion
  push_cast
  ring

theorem signed_expansion (f : ℕ → ℤ) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hf : ∀ n, f (n+2) = (n+1 : ℤ)*f (n+1) - f n) (N : ℕ) :
    f (N+1) = ∑ k ∈ Finset.range (N+1), (-1 : ℤ)^k * coeff N k := by
  change f (N+1) = expansion N
  induction N using Nat.twoStepInduction with
  | zero => simp [expansion, coeff, hf1]
  | one => norm_num [expansion, coeff, hf, hf0, hf1, Finset.sum_range_succ]
  | more n ih0 ih1 =>
    calc
      f (n+2+1) = (n+2 : ℤ)*f (n+1+1) - f (n+1) := by
        simpa [add_assoc] using hf (n+1)
      _ = (n+2 : ℤ)*expansion (n+1) - expansion n := by rw [ih0, ih1]
      _ = expansion (n+2) := (expansion_step n).symm

lemma expansion_truncate (r : ℕ) (hr : 0 < r) :
    expansion (2*r-1) =
      ∑ k ∈ Finset.range r, (-1 : ℤ)^k * coeff (2*r-1) k := by
  unfold expansion
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega : r ≤ 2*r-1+1))
  intro k _ hkr
  have hk : r ≤ k := by simpa using hkr
  rw [coeff_zero_of_lt (by omega : 2*r-1 < 2*k)]
  simp

lemma neg_one_reflect {r i : ℕ} (hr : Even r) (hi : i < r) :
    (-1 : ℤ)^(r-1-i) = -(-1 : ℤ)^i := by
  have hrm : r % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (even_iff_two_dvd.mp hr)
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two i]
  by_cases him : i % 2 = 0
  · have hh : (r-1-i)%2 = 1 := by omega
    norm_num [him, hh]
  · have hh : (r-1-i)%2 = 0 := by omega
    have him' : i % 2 = 1 := by omega
    norm_num [him', hh]

lemma expansion_even_reflect (r : ℕ) (hr : 0 < r) (he : Even r) :
    expansion (2*r-1) =
      -(∑ i ∈ Finset.range r, (-1 : ℤ)^i * coeff (2*r-1) (r-1-i)) := by
  calc
    expansion (2*r-1) =
        ∑ k ∈ Finset.range r, (-1 : ℤ)^k * coeff (2*r-1) k := expansion_truncate r hr
    _ = ∑ i ∈ Finset.range r,
        (-1 : ℤ)^(r-1-i) * coeff (2*r-1) (r-1-i) :=
      (Finset.sum_range_reflect _ r).symm
    _ = -(∑ i ∈ Finset.range r, (-1 : ℤ)^i * coeff (2*r-1) (r-1-i)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [neg_one_reflect he (Finset.mem_range.mp hi)]
      ring

theorem reindexed_a_expansion (j : ℕ) :
    let r := 2*(j+1)
    (OMA.S_oeis_a056921.a (8*j+3) : ℤ) =
      -(∑ i ∈ Finset.range r, (-1 : ℤ)^i * coeff (2*r-1) (r-1-i)) := by
  let r := 2*(j+1)
  change (OMA.S_oeis_a056921.a (8*j+3) : ℤ) =
    -(∑ i ∈ Finset.range r, (-1 : ℤ)^i * coeff (2*r-1) (r-1-i))
  obtain ⟨f, hf0, hf1, hf⟩ := OMA.R_oeis_a056921_R1.exists_f
  have hr : 0 < r := by dsimp [r]; omega
  have he : Even r := ⟨j+1, by dsimp [r]; omega⟩
  have ha := (OMA.R_oeis_a056921_R1.a_f f hf0 hf1 hf (4*j+1)).2
  rw [show 2*(4*j+1)+1 = 8*j+3 by omega,
    show 4*j+1+3 = 2*r by dsimp [r]; omega] at ha
  have hs := signed_expansion f hf0 hf1 hf (2*r-1)
  have hn : 2*r-1+1 = 2*r := by omega
  have hfexp : f (2*r) = expansion (2*r-1) := by
    simpa [expansion, hn] using hs
  rw [ha, hfexp, expansion_even_reflect r hr he]

end RecurrenceFactorial
