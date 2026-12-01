import OMAReductions.R_oeis_a056921_R1

/-!
2-adic arithmetic for A056921 and its centered factorial expansion. The underlying
sequence and its signed-recurrence bridge are the published work of
@mrsirrisrm. The factorial-sum valuation argument is by @marbin2050,
formalized with Codex assistance. The unconditional formula for the actual
sequence is proved in `RecurrenceTwoComplete.valuation`, combining these
lemmas with the integral expansion in `RecurrenceFactorial`.
-/

namespace RecurrenceTwo

open OMA.S_oeis_a056921

/-- The centered product occurring after reindexing the factorial formula. -/
def centeredProduct (r : ℤ) (j : ℕ) : ℤ :=
  ∏ i ∈ Finset.range j, (r^2 - ((i+1 : ℕ) : ℤ)^2)

lemma four_dvd_square_sub_square {r s : ℤ} (hr : Even r) (hs : Even s) :
    (4 : ℤ) ∣ r^2-s^2 := by
  obtain ⟨u, rfl⟩ := hr
  obtain ⟨v, rfl⟩ := hs
  refine ⟨u^2-v^2, ?_⟩
  ring

lemma four_dvd_factor_pair {r : ℤ} (hr : Even r) (j : ℕ) :
    (4 : ℤ) ∣ (r^2-((j+1 : ℕ) : ℤ)^2) * (r^2-((j+2 : ℕ) : ℤ)^2) := by
  by_cases hj : j % 2 = 0
  · have he : Even (((j+2 : ℕ) : ℤ)) := by
      use ((j / 2 + 1 : ℕ) : ℤ)
      exact_mod_cast (show j+2 = (j/2+1)+(j/2+1) by omega)
    exact dvd_mul_of_dvd_right (four_dvd_square_sub_square hr he) _
  · have he : Even (((j+1 : ℕ) : ℤ)) := by
      use ((j / 2 + 1 : ℕ) : ℤ)
      exact_mod_cast (show j+1 = (j/2+1)+(j/2+1) by omega)
    exact dvd_mul_of_dvd_left (four_dvd_square_sub_square hr he) _

/-- Each pair of consecutive factors supplies a factor 4. -/
theorem centeredProduct_dvd {r : ℤ} (hr : Even r) (j : ℕ) :
    (4 : ℤ)^(j/2) ∣ centeredProduct r j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [centeredProduct]
  | one => simp [centeredProduct]
  | more j ih _ =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := four_dvd_factor_pair hr j
    have hj : (j+2)/2 = j/2+1 := by omega
    refine ⟨u*v, ?_⟩
    have hp : centeredProduct r (j+2) = centeredProduct r j *
        ((r^2-((j+1 : ℕ) : ℤ)^2) * (r^2-((j+2 : ℕ) : ℤ)^2)) := by
      simp [centeredProduct, Finset.prod_range_succ, mul_assoc, add_assoc]
    rw [hp, hu, hv, hj, pow_succ]
    ring

/-- The squared numerator beyond its initial r² has the required
2^(4 floor(j/2)) divisibility. -/
theorem centeredProduct_square_dvd {r : ℤ} (hr : Even r) (j : ℕ) :
    (2 : ℤ)^(4*(j/2)) ∣ centeredProduct r j ^ 2 := by
  obtain ⟨u, hu⟩ := centeredProduct_dvd hr j
  refine ⟨u^2, ?_⟩
  rw [hu, mul_pow, ← pow_mul]
  have he : (4 : ℤ)^((j/2)*2) = 2^(4*(j/2)) := by
    rw [show (4 : ℤ) = 2^2 by norm_num, ← pow_mul]
    congr 1
    omega
  rw [he]

/-- Legendre's estimate needed for every non-leading summand. -/
theorem factorial_valuation_bound (j : ℕ) (hj : 2 ≤ j) :
    padicValNat 2 (2*j+1).factorial ≤ 4*(j/2) := by
  have hf : padicValNat 2 (2*j+1).factorial = padicValNat 2 j.factorial + j := by
    rw [padicValNat_factorial_mul_add j (by decide : 1 < 2), padicValNat_factorial_mul]
  rw [hf]
  by_cases he : j % 2 = 0
  · have hb := padicValNat_factorial_lt_of_ne_zero 2 (show j ≠ 0 by omega)
    omega
  · have hjform : j = 2*(j/2)+1 := by omega
    have hf' : padicValNat 2 j.factorial =
        padicValNat 2 (j/2).factorial + j/2 := by
      conv_lhs => rw [hjform]
      rw [padicValNat_factorial_mul_add (j/2) (by decide : 1 < 2),
        padicValNat_factorial_mul]
    have hb := padicValNat_factorial_lt_of_ne_zero 2 (show j/2 ≠ 0 by omega)
    omega

/-- Every integral reindexed coefficient with j≥2 is divisible by
2^(2 v₂(r)). The factorial identity itself is an explicit premise. -/
theorem coefficient_tail_divisibility {r c : ℤ} (hr : Even r) (j : ℕ) (hj : 2 ≤ j)
    (hc : ((2*j+1).factorial : ℤ) * c = (r * centeredProduct r j)^2) :
    (2 : ℤ)^(2 * padicValInt 2 r) ∣ c := by
  by_cases hc0 : c = 0
  · simp [hc0]
  have hf0 : ((2*j+1).factorial : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod : r * centeredProduct r j ≠ 0 := by
    intro hz
    rw [hz] at hc
    exact mul_ne_zero hf0 hc0 (by simpa using hc)
  have hr0 := (mul_ne_zero_iff.mp hprod).1
  have hq0 := (mul_ne_zero_iff.mp hprod).2
  have hQ := (padicValInt_dvd_iff (p := 2) (4*(j/2))
    (centeredProduct r j ^ 2)).mp (centeredProduct_square_dvd hr j)
  have hQ' : 4*(j/2) ≤ 2 * padicValInt 2 (centeredProduct r j) := by
    rcases hQ with hz | hQ
    · exact (pow_ne_zero 2 hq0 hz).elim
    · simpa only [pow_two, padicValInt.mul hq0 hq0, two_mul] using hQ
  have hv := congrArg (padicValInt 2) hc
  rw [pow_two, padicValInt.mul hf0 hc0, padicValInt.mul hprod hprod,
    padicValInt.mul hr0 hq0, padicValInt.of_nat] at hv
  have hb := factorial_valuation_bound j hj
  apply (padicValInt_dvd_iff (p := 2) _ c).mpr
  right
  omega

/-- The j=1 coefficient has valuation exactly one below all the others. -/
theorem coefficient_one_valuation {r c : ℤ} (hr : Even r) (hr0 : r ≠ 0)
    (hc : 6*c = (r*(r^2-1))^2) :
    padicValInt 2 c + 1 = 2 * padicValInt 2 r := by
  have hodd : ¬ (2 : ℤ) ∣ r^2-1 := by
    obtain ⟨u, hu⟩ := hr
    have he : r^2-1 = 4*u^2-1 := by rw [hu]; ring
    rintro ⟨v, hv⟩
    omega
  have hq0 : r^2-1 ≠ 0 := by
    intro hz
    exact hodd (hz ▸ dvd_zero 2)
  have hprod : r*(r^2-1) ≠ 0 := mul_ne_zero hr0 hq0
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hc
    exact pow_ne_zero 2 hprod hc.symm
  have hv := congrArg (padicValInt 2) hc
  rw [pow_two, padicValInt.mul (by norm_num : (6 : ℤ) ≠ 0) hc0,
    padicValInt.mul hprod hprod, padicValInt.mul hr0 hq0,
    padicValInt.eq_zero_of_not_dvd hodd] at hv
  have h6 : padicValInt 2 (6 : ℤ) = 1 := by decide +kernel
  omega

/-- The valuation of an alternating factorial sum with integral
coefficients satisfying the centered-product identities. -/
theorem factorial_sum_valuation {r : ℤ} (hr : Even r) (hr0 : r ≠ 0)
    (s : Finset ℕ) (h1 : 1 ∈ s) (c : ℕ → ℤ)
    (hc0 : c 0 = r^2) (hc1 : 6*c 1 = (r*(r^2-1))^2)
    (hct : ∀ j ∈ s, 2 ≤ j →
      ((2*j+1).factorial : ℤ) * c j = (r * centeredProduct r j)^2) :
    padicValInt 2 (∑ j ∈ s, (-1 : ℤ)^j * c j) + 1 = 2 * padicValInt 2 r := by
  have hv := coefficient_one_valuation hr hr0 hc1
  have hc10 : c 1 ≠ 0 := by
    intro hz
    rw [hz, padicValInt.zero] at hv
    omega
  let e := padicValInt 2 (c 1)
  have hnot : ¬ (2 : ℤ)^(e+1) ∣ c 1 := by
    intro hd
    rcases (padicValInt_dvd_iff (p := 2) (e+1) (c 1)).mp hd with hz | hle
    · exact hc10 hz
    · dsimp [e] at hle
      omega
  let tail : ℤ := ∑ j ∈ s.erase 1, (-1 : ℤ)^j * c j
  have htail : (2 : ℤ)^(e+1) ∣ tail := by
    rw [show e+1 = 2*padicValInt 2 r from hv]
    apply Finset.dvd_sum
    intro j hj
    have hj1 := Finset.mem_erase.mp hj
    apply dvd_mul_of_dvd_right
    by_cases hj0 : j = 0
    · rw [hj0, hc0]
      apply (padicValInt_dvd_iff (p := 2) _ (r^2)).mpr
      right
      rw [pow_two, padicValInt.mul hr0 hr0]
      omega
    · exact coefficient_tail_divisibility hr j (by omega) (hct j hj1.2 (by omega))
  have hsum : (∑ j ∈ s, (-1 : ℤ)^j * c j) = tail - c 1 := by
    have hh := Finset.sum_erase_add s (fun j => (-1 : ℤ)^j * c j) h1
    simpa [tail, sub_eq_add_neg] using hh.symm
  have hnd : ¬ (2 : ℤ)^(e+1) ∣ tail-c 1 := by
    intro hd
    apply hnot
    have h := htail.sub hd
    have he : tail-(tail-c 1) = c 1 := by ring
    rwa [he] at h
  have hsum0 : tail-c 1 ≠ 0 := by
    intro hz
    exact hnd (hz ▸ dvd_zero _)
  have hlow : (2 : ℤ)^e ∣ tail-c 1 := by
    have ht : (2 : ℤ)^e ∣ tail :=
      (pow_dvd_pow 2 (by omega : e ≤ e+1)).trans htail
    exact ht.sub (padicValInt_dvd (p := 2) (c 1))
  have hlo : e ≤ padicValInt 2 (tail-c 1) := by
    rcases (padicValInt_dvd_iff (p := 2) _ _).mp hlow with hz | hle
    · exact (hsum0 hz).elim
    · exact hle
  have hhi : padicValInt 2 (tail-c 1) < e+1 := by
    by_contra hh
    apply hnd
    exact (padicValInt_dvd_iff (p := 2) _ _).mpr (Or.inr (by omega))
  rw [hsum]
  dsimp [e] at hlo hhi
  omega

/-- Transport from an integral factorial expansion to the upstream
valuation target. `RecurrenceTwoComplete` supplies all premises. -/
theorem actual_valuation_of_factorial_expansion (j : ℕ) (c : ℕ → ℤ)
    (hc0 : c 0 = ((2 : ℤ)*(j+1))^2)
    (hc1 : 6*c 1 = ((2*(j+1 : ℤ))*((2*(j+1 : ℤ))^2-1))^2)
    (hct : ∀ i ∈ Finset.range (2*(j+1)), 2 ≤ i →
      ((2*i+1).factorial : ℤ) * c i =
        ((2*(j+1 : ℤ)) * centeredProduct (2*(j+1 : ℤ)) i)^2)
    (ha : (a (8*j+3) : ℤ) =
      -(∑ i ∈ Finset.range (2*(j+1)), (-1 : ℤ)^i * c i)) :
    padicValNat 2 (a (8*j+3)) = 1 + 2*padicValNat 2 (j+1) := by
  have hr : Even (2*(j+1 : ℤ)) := ⟨j+1, by ring⟩
  have hr0 : (2*(j+1 : ℤ)) ≠ 0 := by positivity
  have hs := factorial_sum_valuation hr hr0 (Finset.range (2*(j+1)))
    (by simp; omega) c hc0 hc1 hct
  have hv : padicValNat 2 (a (8*j+3)) =
      padicValInt 2 (∑ i ∈ Finset.range (2*(j+1)), (-1 : ℤ)^i * c i) := by
    rw [← padicValInt.of_nat, ha]
    simp [padicValInt]
  have hm : padicValInt 2 (2*(j+1 : ℤ)) = 1 + padicValNat 2 (j+1) := by
    rw [padicValInt.mul (by norm_num : (2 : ℤ) ≠ 0) (by positivity)]
    rw [show (j : ℤ)+1 = ((j+1 : ℕ) : ℤ) by simp, padicValInt.of_nat]
    have h2 : padicValInt 2 (2 : ℤ) = 1 := by decide +kernel
    rw [h2]
  rw [← hv, hm] at hs
  omega

end RecurrenceTwo
