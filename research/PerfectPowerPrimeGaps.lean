import Mathlib

/-!
# The Redmond–Sun implication for OEIS A308658

The sequence definitions follow @Jakeybakeypants's statement-only PR112700:
https://github.com/lefttosolve2/open-math-agents/pull/112700.
Here the Redmond–Sun conjecture is an explicit hypothesis, not an axiom or theorem.
The ten ordered endpoint pairs and their power representations are recorded in
https://oeis.org/A116086 and https://oeis.org/A116455.
The claimed implication is from https://oeis.org/A308658.
Indexing starts at zero, so `pp 0 = 1` corresponds to OEIS row one.
-/

namespace PerfectPowerPrimeGaps

/-- Positive perfect powers, including one. -/
def IsPerfectPower (m : ℕ) : Prop := ∃ a b : ℕ, 1 ≤ a ∧ 2 ≤ b ∧ m=a^b

noncomputable def pp (n : ℕ) : ℕ := Nat.nth IsPerfectPower n

noncomputable def A (n k : ℕ) : ℕ :=
  Nat.primeCounting (pp (n+k)) - Nat.primeCounting (pp n)

/-- The ten ordered endpoint pairs stated in the Redmond–Sun conjecture. -/
def exceptions : Finset (ℕ × ℕ) :=
  {(8,9),(25,27),(32,36),(121,125),(2187,2197),(3125,3136),
   (32761,32768),(79507,79524),(97336,97344),(503284356,503284375)}

/-- Every prime-free interval between distinct perfect powers greater than one
belongs to the stated finite list. This is the explicit conjectural premise. -/
def RedmondSun : Prop :=
  ∀ x y : ℕ, IsPerfectPower x → IsPerfectPower y → 1 < x → x < y →
    (¬∃ p : ℕ, p.Prime ∧ x < p ∧ p < y) → (x,y) ∈ exceptions

private lemma infinite_perfect_powers : (Set.ofPred IsPerfectPower).Infinite := by
  have hs : StrictMono (fun n : ℕ => (n+1)^2) := by
    intro a b hab
    nlinarith
  exact Set.infinite_of_injective_forall_mem hs.injective
    (fun n => ⟨n+1,2,by omega,by decide,rfl⟩)

lemma pp_strictMono : StrictMono pp := Nat.nth_strictMono infinite_perfect_powers

lemma pp_perfect (n : ℕ) : IsPerfectPower (pp n) :=
  Nat.nth_mem_of_infinite infinite_perfect_powers n

private lemma perfect_pos {m : ℕ} (hm : IsPerfectPower m) : 0 < m := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hm
  positivity

private lemma perfect_one_or_four {m : ℕ} (hm : IsPerfectPower m) : m=1 ∨ 4 ≤ m := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hm
  by_cases h : a=1
  · simp [h]
  · right
    calc
      4 = (2:ℕ)^2 := rfl
      _ ≤ a^2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ a^b := Nat.pow_le_pow_right (by omega) hb

lemma perfect_not_prime {m : ℕ} (hm : IsPerfectPower m) : ¬m.Prime := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hm
  exact Nat.Prime.not_prime_pow hb

private lemma counting_increases {x y p : ℕ} (hp : p.Prime) (hx : x < p) (hy : p ≤ y) :
    Nat.primeCounting x < Nat.primeCounting y := by
  exact (Nat.monotone_primeCounting' (by omega : x+1 ≤ p)).trans_lt
    (Nat.count_strict_mono hp (by omega : p < y+1))

private lemma no_prime_of_zero (n k : ℕ) (hz : A n k=0) :
    ¬∃ p : ℕ, p.Prime ∧ pp n < p ∧ p < pp (n+k) := by
  rintro ⟨p,hp,hx,hy⟩
  have := counting_increases hp hx hy.le
  dsimp [A] at hz
  omega

private lemma left_gt_one_of_zero (n : ℕ) (hz : A n 1=0) : 1 < pp n := by
  have hpos := perfect_pos (pp_perfect n)
  by_contra! h
  have heq : pp n=1 := by omega
  have hlt := pp_strictMono (show n < n+1 by omega)
  have h4 : 4 ≤ pp (n+1) := by
    rcases perfect_one_or_four (pp_perfect (n+1)) with hh|hh <;> omega
  exact no_prime_of_zero n 1 hz ⟨2,Nat.prime_two,by omega,by omega⟩

lemma zero_gap_exception (hRS : RedmondSun) (n : ℕ) (hz : A n 1=0) :
    (pp n, pp (n+1)) ∈ exceptions :=
  hRS _ _ (pp_perfect _) (pp_perfect _) (left_gt_one_of_zero n hz)
    (pp_strictMono (by omega)) (no_prime_of_zero n 1 hz)

private lemma no_exception_chain :
    ∀ e ∈ exceptions, ∀ f ∈ exceptions, e.2 ≠ f.1 := by decide

/-- Under Redmond–Sun, two consecutive zero gaps are impossible. -/
theorem no_consecutive_zero_gaps (hRS : RedmondSun) (n : ℕ) :
    ¬(A n 1=0 ∧ A (n+1) 1=0) := by
  rintro ⟨ha,hb⟩
  exact no_exception_chain _ (zero_gap_exception hRS n ha)
    _ (zero_gap_exception hRS (n+1) hb) rfl

/-- Every interval spanning at least two successive gaps contains a prime. -/
theorem positive_wide_gap (hRS : RedmondSun) (n k : ℕ) (hk : 1 < k) : 0 < A n k := by
  have h01 := pp_strictMono.monotone (show n ≤ n+1 by omega)
  have h12 := pp_strictMono.monotone (show n+1 ≤ n+1+1 by omega)
  have h2k := pp_strictMono.monotone (show n+1+1 ≤ n+k by omega)
  have hc01 := Nat.monotone_primeCounting h01
  have hc12 := Nat.monotone_primeCounting h12
  have hc2k := Nat.monotone_primeCounting h2k
  by_contra! h
  have hz : A n k=0 := by omega
  have hza : A n 1=0 := by dsimp [A] at *; omega
  have hzb : A (n+1) 1=0 := by dsimp [A] at *; omega
  exact no_consecutive_zero_gaps hRS n ⟨hza,hzb⟩

private def leftEndpoints : Finset ℕ := exceptions.image Prod.fst

private lemma zero_left_mem (hRS : RedmondSun) {n : ℕ} (hn : A n 1=0) :
    pp n ∈ leftEndpoints := Finset.mem_image.mpr ⟨_,zero_gap_exception hRS n hn,rfl⟩

/-- Redmond–Sun implies that only finitely many rows have a zero first entry. -/
theorem finite_zero_gaps (hRS : RedmondSun) : Set.Finite {n : ℕ | A n 1=0} := by
  have hf : Set.Finite (pp ⁻¹' (leftEndpoints : Set ℕ)) :=
    Set.Finite.preimage pp_strictMono.injective.injOn leftEndpoints.finite_toSet
  exact hf.subset (fun n hn => zero_left_mem hRS hn)

/-- There are at most ten zero first-column entries, conditionally on Redmond–Sun. -/
theorem at_most_ten_zero_gaps (hRS : RedmondSun) : {n : ℕ | A n 1=0}.ncard ≤ 10 := by
  rw [← Set.ncard_image_of_injective {n : ℕ | A n 1=0} pp_strictMono.injective]
  have hs : pp '' {n : ℕ | A n 1=0} ⊆ (leftEndpoints : Set ℕ) := by
    rintro _ ⟨n,hn,rfl⟩
    exact zero_left_mem hRS hn
  have hc : (leftEndpoints : Set ℕ).ncard=10 := by
    rw [Set.ncard_coe_finset]
    decide
  exact hc ▸ Set.ncard_le_ncard hs leftEndpoints.finite_toSet

/-- A first gap starting beyond the largest listed left endpoint is positive. -/
theorem positive_after_last_exception (hRS : RedmondSun) (n : ℕ)
    (hn : 503284356 < pp n) : 0 < A n 1 := by
  have hb : ∀ x ∈ leftEndpoints, x ≤ 503284356 := by decide
  by_contra! hz
  have hz' : A n 1=0 := by omega
  have := hb _ (zero_left_mem hRS hz')
  omega

/-- The actual conditional implication stated in the OEIS source. -/
theorem oeis_implication (hRS : RedmondSun) :
    Set.Finite {n : ℕ | A n 1=0} ∧ ∀ n k : ℕ, 1 < k → 0 < A n k :=
  ⟨finite_zero_gaps hRS, positive_wide_gap hRS⟩

end PerfectPowerPrimeGaps
