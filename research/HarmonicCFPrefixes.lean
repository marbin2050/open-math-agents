import Mathlib

/-!
# Large prime factors in harmonic-number denominators

This supports the denominator part of OEIS A091590, whose harmonic sums are
Mathlib's `harmonic` (equivalently the sum of `1/i` over `1 ≤ i ≤ N`).
The split into indices divisible and indivisible by p is classical; see
P. Shiu, The denominators of harmonic numbers, arXiv:1607.02863v2, introduction,
and B.-L. Wu and Y.-G. Chen, arXiv:1711.00184, Lemma 2.1.
The uniform fixed-K argument is classical: D. W. Boyd, Experimental Mathematics
3 (1994), section 5, p. 293, and D. E. Speyer's June 22, 2015 answer at
https://math.stackexchange.com/questions/1292012/ . This is an independent
formalization, not a new arithmetic result or copied Lean proof.
No continued-fraction length limit or equidistribution theorem is assumed here.
-/

namespace HarmonicCFPrefixes

lemma harmonic_prime_split (p N : ℕ) (hp : 0 < p) :
    (p:ℚ)*harmonic N = harmonic (N/p) +
      ∑ i ∈ Finset.range N, if p ∣ i+1 then 0 else (p:ℚ)/((i+1:ℕ):ℚ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [harmonic_succ,mul_add,ih,Finset.sum_range_succ]
    by_cases hd : p ∣ N+1
    · rw [if_pos hd,Nat.succ_div_of_dvd hd,harmonic_succ]
      have he : N+1=p*(N/p+1) := by
        have hh := Nat.mul_div_cancel' hd
        rw [Nat.succ_div_of_dvd hd] at hh
        exact hh.symm
      have hpQ : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have ht : (p:ℚ)*((N+1:ℕ):ℚ)⁻¹ = ((N/p+1:ℕ):ℚ)⁻¹ := by
        rw [he]
        push_cast
        field_simp
      rw [ht]
      ring
    · rw [if_neg hd,Nat.succ_div_of_not_dvd hd]
      rw [div_eq_mul_inv]
      push_cast
      ring

private lemma filtered_split (p N : ℕ) (hp : 0 < p) :
    (p:ℚ)*harmonic N = harmonic (N/p) +
      ∑ i ∈ (Finset.range N).filter (fun i => ¬p ∣ i+1), (p:ℚ)/((i+1:ℕ):ℚ) := by
  rw [harmonic_prime_split p N hp,Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : p ∣ i+1 <;> simp [h]

/-- Removing the p-divisible indices from `p*H_N` leaves a positive p-adic error. -/
theorem harmonic_split_error_positive (p N : ℕ) (hp : p.Prime) (hN : 0 < N) :
    0 < padicValRat p ((p:ℚ)*harmonic N-harmonic (N/p)) := by
  let : Fact p.Prime := ⟨hp⟩
  let S := (Finset.range N).filter (fun i => ¬p ∣ i+1)
  let F (i : ℕ) : ℚ := (p:ℚ)/((i+1:ℕ):ℚ)
  have hS : S.Nonempty := by
    refine ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN,?_⟩⟩
    simpa only [Nat.zero_add,Nat.dvd_one] using hp.ne_one
  have hpos (i : ℕ) : 0 < F i :=
    div_pos (Nat.cast_pos.mpr hp.pos) (by positivity)
  have hreference : F (p-1)=1 := by
    dsimp [F]
    rw [Nat.sub_add_cancel hp.pos]
    exact div_self (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hv : 0 < padicValRat p (∑ i ∈ S, F i) := by
    have h := padicValRat.lt_sum_of_lt (p := p) (j := p-1) (F := F) hS ?_ hpos
    · simpa only [hreference,padicValRat.one] using h
    · intro i hi
      have hnd := (Finset.mem_filter.mp hi).2
      rw [hreference,padicValRat.one]
      dsimp [F]
      rw [padicValRat.div (Nat.cast_ne_zero.mpr hp.ne_zero)
        (by positivity : ((i+1:ℕ):ℚ) ≠ 0),padicValRat.self hp.one_lt,
        padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hnd]
      norm_num
  have hs := filtered_split p N hp.pos
  have he : (p:ℚ)*harmonic N-harmonic (N/p)=∑ i ∈ S, F i := by
    dsimp [S,F]
    linarith only [hs]
  rwa [he]

private lemma small_harmonic_valuation (p m : ℕ) (hp : p.Prime)
    (hm : 0 < m) (hmp : m < p) (hnum : ¬(p:ℤ) ∣ (harmonic m).num) :
    padicValRat p (harmonic m)=0 := by
  let : Fact p.Prime := ⟨hp⟩
  let F (i : ℕ) : ℚ := ((i+1:ℕ):ℚ)⁻¹
  have hreference : F (p-1)=(p:ℚ)⁻¹ := by
    dsimp [F]
    rw [Nat.sub_add_cancel hp.pos]
  have hnonneg : 0 ≤ padicValRat p (harmonic m) := by
    have h := padicValRat.lt_sum_of_lt (p := p) (j := p-1) (F := F)
      (Finset.nonempty_range_iff.mpr hm.ne') ?_ ?_
    · rw [hreference,padicValRat.inv,padicValRat.self hp.one_lt] at h
      change -1 < padicValRat p (harmonic m) at h
      omega
    · intro i hi
      have hip : i+1 < p := by have := Finset.mem_range.mp hi; omega
      have hnd : ¬p ∣ i+1 := Nat.not_dvd_of_pos_of_lt (by omega) hip
      rw [hreference,padicValRat.inv,padicValRat.self hp.one_lt]
      dsimp [F]
      rw [padicValRat.inv,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hnd]
      norm_num
    · intro i
      dsimp [F]
      positivity
  have hzero := padicValInt.eq_zero_of_not_dvd hnum
  rw [padicValRat_def,hzero] at hnonneg ⊢
  have : padicValNat p (harmonic m).den=0 := by omega
  simp [this]

/-- For `p ≤ N < p²`, a prime persists in the denominator unless it divides
the numerator of the much smaller harmonic number `H_(N/p)`. -/
theorem large_prime_valuation (p N : ℕ) (hp : p.Prime) (hlo : p ≤ N)
    (hhi : N < p^2) (hnum : ¬(p:ℤ) ∣ (harmonic (N/p)).num) :
    padicValRat p (harmonic N) = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hN : 0 < N := hp.pos.trans_le hlo
  have hm : 0 < N/p := Nat.div_pos hlo hp.pos
  have hmp : N/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using hhi)
  have hzero := small_harmonic_valuation p (N/p) hp hm hmp hnum
  have herr := harmonic_split_error_positive p N hp hN
  let E : ℚ := (p:ℚ)*harmonic N-harmonic (N/p)
  have hE : E ≠ 0 := by
    intro he
    have hh : 0 < padicValRat p E := herr
    rw [he,padicValRat.zero] at hh
    omega
  have hH : harmonic (N/p) ≠ 0 := (harmonic_pos hm.ne').ne'
  have hsum : harmonic (N/p)+E=(p:ℚ)*harmonic N := by dsimp [E]; ring
  have hsum0 : harmonic (N/p)+E ≠ 0 := by
    rw [hsum]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) (harmonic_pos hN.ne').ne'
  have hlt : padicValRat p (harmonic (N/p)) < padicValRat p E := by
    rw [hzero]
    exact herr
  have hval := padicValRat.add_eq_of_lt (p := p) hsum0 hH hE hlt
  rw [hsum,padicValRat.mul (Nat.cast_ne_zero.mpr hp.ne_zero)
    (harmonic_pos hN.ne').ne',padicValRat.self hp.one_lt,hzero] at hval
  omega

theorem large_prime_denominator (p N : ℕ) (hp : p.Prime) (hlo : p ≤ N)
    (hhi : N < p^2) (hnum : ¬(p:ℤ) ∣ (harmonic (N/p)).num) :
    p ∣ (harmonic N).den := by
  by_contra hn
  have hd := padicValNat.eq_zero_of_not_dvd hn
  have hv := large_prime_valuation p N hp hlo hhi hnum
  rw [padicValRat_def,hd] at hv
  omega

/-- A particularly simple unconditional range: every prime in `(N/2,N]`
divides the reduced harmonic denominator. -/
theorem upper_half_prime_denominator (p N : ℕ) (hp : p.Prime)
    (hlo : p ≤ N) (hhi : N < 2*p) : p ∣ (harmonic N).den := by
  have hmlo : 1 ≤ N/p := Nat.div_pos hlo hp.pos
  have hmhi : N/p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hhi
  have hm : N/p=1 := by omega
  apply large_prime_denominator p N hp hlo
  · nlinarith [hp.two_le]
  · rw [hm]
    norm_num [harmonic] at *
    intro hd
    have hd' : p ∣ 1 := by exact_mod_cast hd
    exact hp.ne_one (Nat.dvd_one.mp hd')

/-- The same criterion for the interval-sum expression used by the statement. -/
theorem interval_sum_denominator (p N : ℕ) (hp : p.Prime) (hlo : p ≤ N)
    (hhi : N < p^2) (hnum : ¬(p:ℤ) ∣ (harmonic (N/p)).num) :
    p ∣ (∑ i ∈ Finset.Icc 1 N, 1/(i:ℚ)).den := by
  simpa only [harmonic_eq_sum_Icc,one_div] using
    large_prime_denominator p N hp hlo hhi hnum

/-- For every fixed K, eventually every prime in `(N/K,N]` persists.
The lower bound is written as `N < K*p` to avoid real division. -/
theorem eventually_large_primes_persist (K : ℕ) (hK : 2 ≤ K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ p : ℕ, p.Prime → N < K*p → p ≤ N →
      p ∣ (harmonic N).den := by
  let C := K + (Finset.range K).sup (fun m => (harmonic m).num.natAbs)
  refine ⟨K*(C+1),?_⟩
  intro N hN p hp hsmall hlo
  have hCp : C < p := by nlinarith
  have hKp : K ≤ p := by dsimp [C] at hCp; omega
  have hhi : N < p^2 := by nlinarith
  apply large_prime_denominator p N hp hlo hhi
  have hmpos : 0 < N/p := Nat.div_pos hlo hp.pos
  have hmK : N/p < K := (Nat.div_lt_iff_lt_mul hp.pos).mpr hsmall
  have hnumpos : 0 < (harmonic (N/p)).num.natAbs := by
    exact Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (harmonic_pos hmpos.ne').ne')
  have hnumbound : (harmonic (N/p)).num.natAbs < p := by
    have hs := Finset.le_sup (f := fun m => (harmonic m).num.natAbs)
      (Finset.mem_range.mpr hmK)
    dsimp [C] at hCp
    omega
  intro hd
  have hd' : p ∣ (harmonic (N/p)).num.natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  exact (Nat.not_dvd_of_pos_of_lt hnumpos hnumbound) hd'

end HarmonicCFPrefixes
