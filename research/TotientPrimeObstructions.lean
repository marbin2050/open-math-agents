import Mathlib

/-!
# Structural obstructions for the prime-square totient conjecture of A233566

Zhi-Wei Sun's second conjecture (2013), https://oeis.org/A233566, asks for every
n>2 a prime p < n such that p^2*phi(n-p)-1 is prime. These lemmas concern forbidden
positive distances m=n-p; they do not construct a counterexample n.
The prior reduction is by @eltociear, PR31099. The finite part through10000
was proved in PR36522 by @npnelson and revised in PR55288 by @VashaTS.
The proofs below independently use factorization, congruences, and the classical
Dirichlet theorem from Mathlib; no finite witness certificates are reused.
-/
namespace TotientPrimeLocal

private lemma square_sub_one_prime_iff (x : ℕ) : (x^2-1).Prime ↔ x=2 := by
  constructor
  · intro hp
    have hx : 2  ≤  x := by
      by_contra hn
      have hx' : x  ≤  1 := by omega
      interval_cases x <;> norm_num at hp
    have hs : x-1+1=x := Nat.sub_add_cancel (by omega)
    have hsq : 1  ≤  x^2 := by nlinarith
    have hfac : x^2-1 = (x-1)*(x+1) := by
      have hs' := Nat.sub_add_cancel hsq
      nlinarith
    have hd : x-1 ∣ x^2-1 := ⟨x+1,hfac⟩
    rcases hp.eq_one_or_self_of_dvd (x-1) hd with h1 | hxq
    · omega
    · have hs' := Nat.sub_add_cancel hsq
      nlinarith
  · rintro rfl
    norm_num

/- Exact square-totient obstruction, including its only small exceptions. -/
theorem square_totient_prime_iff (p m : ℕ) (hp : p.Prime)
    (hm : IsSquare m.totient) :
    (p^2*m.totient-1).Prime ↔ p=2 ∧ (m=1 ∨ m=2) := by
  obtain ⟨t, ht⟩ := hm
  have heq : p^2*m.totient = (p*t)^2 := by rw [ht]; ring
  constructor
  · intro hq
    have hpt : p*t=2 := square_sub_one_prime_iff (p*t) |>.mp (by simpa only [heq] using hq)
    have htp : 0  <  t := by
      by_contra hn
      have ht0 : t=0 := by omega
      simp [ht0] at hpt
    have hpd : p ∣ 2 := ⟨t,hpt.symm⟩
    have hple := Nat.le_of_dvd (by decide : 0 < 2) hpd
    have hp2 : p=2 := by have := hp.two_le; omega
    have ht1 : t=1 := by rw [hp2] at hpt; omega
    have hm1 : m.totient=1 := by simpa [ht1] using ht
    exact ⟨hp2,Nat.totient_eq_one_iff.mp hm1⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num

private lemma multiplier_mod_three_iff (p t : ℕ) (hp : p.Prime)
    (ht : 4  ≤  t) (ht3 : t%3=1) :
    (p^2*t-1).Prime ↔ p=3 ∧ (9*t-1).Prime := by
  by_cases hp3 : p=3
  · subst p
    norm_num
  · have hmod0 : p%3 ≠ 0 := by
      intro hz
      have hd := Nat.dvd_of_mod_eq_zero hz
      rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | hself
      · norm_num at h1
      · exact hp3 hself.symm
    have hcases : p%3=1 ∨ p%3=2 := by have := Nat.mod_lt p (by decide : 0 < 3); omega
    have hsq : p^2%3=1 := by
      rcases hcases with h | h <;> norm_num [Nat.pow_mod,h]
    have hprodmod : (p^2*t)%3=1 := by rw [Nat.mul_mod,hsq,ht3]
    have hd3 : 3 ∣ p^2*t-1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hpsq : 4  ≤  p^2 := by have := hp.two_le; nlinarith
    have hprod : 16  ≤  p^2*t := Nat.mul_le_mul hpsq ht
    have hnot : ¬ (p^2*t-1).Prime := by
      intro hq
      rcases hq.eq_one_or_self_of_dvd 3 hd3 with h1 | hself
      · norm_num at h1
      · omega
    simp [hp3,hnot]

/- Exact restriction when the totient is 1 modulo3. -/
theorem totient_mod_three_witness_iff (p m : ℕ) (hp : p.Prime)
    (hm2 : 2 < m) (hm3 : m.totient%3=1) :
    (p^2*m.totient-1).Prime ↔ p=3 ∧ (9*m.totient-1).Prime := by
  have hpos : 0 < m.totient := Nat.totient_pos.mpr (by omega)
  have hne : m.totient ≠ 1 := by
    intro he
    rcases Nat.totient_eq_one_iff.mp he with h | h <;> omega
  exact multiplier_mod_three_iff p m.totient hp (by omega) hm3

/- For a prime distance 2 modulo3, p=3 is the only possible witness prime. -/
theorem prime_distance_witness_iff (p m : ℕ) (hp : p.Prime) (hm : m.Prime)
    (hm2 : 2 < m) (hm3 : m%3=2) :
    (p^2*m.totient-1).Prime ↔ p=3 ∧ (9*m-10).Prime := by
  have hphi : m.totient=m-1 := Nat.totient_prime hm
  have hmod : m.totient%3=1 := by rw [hphi]; omega
  have hval : 9*m.totient-1=9*m-10 := by rw [hphi]; omega
  simpa only [hval] using totient_mod_three_witness_iff p m hp hm2 hmod

/- An exact equivalent condition for a witness at a fixed prime distance. -/
theorem exists_prime_distance_witness_iff (m : ℕ) (hm : m.Prime)
    (hm2 : 2 < m) (hm3 : m%3=2) :
    (∃ p : ℕ, p.Prime ∧ (p^2*m.totient-1).Prime) ↔ (9*m-10).Prime := by
  constructor
  · rintro ⟨p,hp,hq⟩
    exact ((prime_distance_witness_iff p m hp hm hm2 hm3).mp hq).2
  · intro hq
    exact ⟨3,Nat.prime_three,(prime_distance_witness_iff 3 m Nat.prime_three hm hm2 hm3).mpr ⟨rfl,hq⟩⟩

/- A prime distance 5 modulo21 is impossible for every prime witness p. -/
theorem bad_prime_distance (m : ℕ) (hm : m.Prime) (hm21 : m%21=5) :
    ∀ p : ℕ, p.Prime → ¬ (p^2*m.totient-1).Prime := by
  have hml : 5  ≤  m := by have := Nat.mod_le m 21; omega
  have hm3 : m%3=2 := by omega
  have hd7 : 7 ∣ 9*m-10 := Nat.dvd_of_mod_eq_zero (by omega)
  intro p hp hq
  have hq' := ((prime_distance_witness_iff p m hp hm (by omega) hm3).mp hq).2
  rcases hq'.eq_one_or_self_of_dvd 7 hd7 with h1 | hself
  · norm_num at h1
  · omega

/- Dirichlet produces cofinally many universally forbidden prime distances. -/
theorem cofinal_bad_prime_distances (N : ℕ) :
    ∃ m>N, m.Prime ∧ m%21=5 ∧
      ∀ p : ℕ, p.Prime → ¬ (p^2*m.totient-1).Prime := by
  obtain ⟨m,hmN,hm,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (by decide : (21 : ℕ) ≠ 0) (by decide : (5 : ℕ).Coprime 21)
  have hm21 : m%21=5 := by simpa only [Nat.ModEq] using hmod
  exact ⟨m,hmN,hm,hm21,bad_prime_distance m hm hm21⟩

/- Every fixed candidate prime fails at arbitrarily large inputs n. -/
theorem cofinal_failure_for_fixed_prime (p N : ℕ) (hp : p.Prime) :
    ∃ n>N, p < n ∧ ¬ (p^2*(n-p).totient-1).Prime := by
  obtain ⟨m,hmN,hm,hm21,hbad⟩ := cofinal_bad_prime_distances N
  have hml : 5  ≤  m := by have := Nat.mod_le m 21; omega
  refine ⟨p+m,by omega,by omega,?_⟩
  simpa using hbad p hp

/- A second infinite family of forbidden distances comes from square totients. -/
theorem odd_power_two_distance_bad (k p : ℕ) (hk : 1  ≤  k) (hp : p.Prime) :
    ¬ (p^2*(2^(2*k+1)).totient-1).Prime := by
  have hphi : (2^(2*k+1)).totient=(2^k)^2 := by
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    norm_num
    rw [← pow_mul, Nat.mul_comm k 2]
  have hsquare : IsSquare (2^(2*k+1)).totient := ⟨2^k,by simpa only [pow_two] using hphi⟩
  have hlarge : 8  ≤  (2 : ℕ)^(2*k+1) := by
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3  ≤  2*k+1)
    simpa using hb
  intro hq
  have hcases := ((square_totient_prime_iff p (2^(2*k+1)) hp hsquare).mp hq).2
  omega

theorem cofinal_bad_square_totient_distances (N : ℕ) :
    ∃ m>N, IsSquare m.totient ∧ ∀ p : ℕ, p.Prime → ¬ (p^2*m.totient-1).Prime := by
  let k := N+1
  let m := 2^(2*k+1)
  have hk : 1  ≤  k := by omega
  have hlarge : N < m := by
    have hp := (2*k+1).lt_two_pow_self
    dsimp [m]
    omega
  have hphi : m.totient=(2^k)^2 := by
    dsimp [m]
    rw [Nat.totient_prime_pow_succ Nat.prime_two]
    norm_num
    rw [← pow_mul, Nat.mul_comm k 2]
  refine ⟨m,hlarge,⟨2^k,by simpa only [pow_two] using hphi⟩,?_⟩
  intro p hp
  exact odd_power_two_distance_bad k p hk hp

/- The restriction in the exact n-p notation of the official conjecture. -/
theorem witness_prime_distance_restriction (n p : ℕ) (hp : p.Prime)
    (hm : (n-p).Prime) (hm2 : 2 < n-p) (hm3 : (n-p)%3=2)
    (hq : (p^2*(n-p).totient-1).Prime) : p=3 ∧ (9*(n-p)-10).Prime :=
  (prime_distance_witness_iff p (n-p) hp hm hm2 hm3).mp hq

/- Uniform necessary conditions in the exact n-p notation, beyond the small exceptions. -/
theorem large_witness_constraints (n p : ℕ) (hn : 4 < n) (hp : p.Prime)
    (hpn : p < n) (hq : (p^2*(n-p).totient-1).Prime) :
    2 < n-p ∧ Even (n-p).totient ∧ ¬ IsSquare (n-p).totient ∧
      (p=3 ∨ (n-p).totient%3 ≠ 1) := by
  have hnsq : ¬ IsSquare (n-p).totient := by
    intro hs
    obtain ⟨hp2,hm⟩ := (square_totient_prime_iff p (n-p) hp hs).mp hq
    rcases hm with hm | hm <;> omega
  have hm2 : 2 < n-p := by
    by_contra hh
    have hc : n-p=0 ∨ n-p=1 ∨ n-p=2 := by omega
    rcases hc with h | h | h <;> rw [h] at hnsq <;> norm_num at hnsq
  refine ⟨hm2,Nat.totient_even hm2,hnsq,?_⟩
  by_cases hp3 : p=3
  · exact Or.inl hp3
  · right
    intro hmod
    exact hp3 ((totient_mod_three_witness_iff p (n-p) hp hm2 hmod).mp hq).1

end TotientPrimeLocal
