import OMAReductions.R_oeis_a354516_R1

/-!
The solution-count interpretation recorded in OEIS A354516 (Jianing Song,
2022): a solution `m` corresponds to the prime `gpf m`, and conversely
the corresponding solution for a prime `p` is `k+p`. The zero gap has
infinitely many solutions, precisely the primes. This formalizes that
known counting identity; no claim about the root's three conjectures is
made here.
-/

namespace OMA.GreatestPrimeFactorCount

open OMA.S_oeis_a354516

lemma gpf_spec {m : ℕ} (hm : 2 ≤ m) :
    (gpf m).Prime ∧ gpf m ∣ m ∧ gpf m ≤ m := by
  have hmem : gpf m ∈ m.primeFactors := by
    change m.primeFactors.sup id ∈ m.primeFactors
    simpa only [Set.image_id, Finset.mem_coe] using
      (Finset.sup_mem_of_nonempty (s := m.primeFactors) (f := id)
        (Nat.nonempty_primeFactors.mpr (by omega : 1 < m)))
  exact ⟨Nat.prime_of_mem_primeFactors hmem, Nat.dvd_of_mem_primeFactors hmem,
    Nat.le_of_mem_primeFactors hmem⟩

lemma gpf_of_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  simp [gpf, hp.primeFactors]

lemma solutions_eq_image (k : ℕ) :
    {m : ℕ | 2 ≤ m ∧ m - gpf m = k} =
      (fun p : ℕ => k+p) '' {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k+p)=p} := by
  ext m
  constructor
  · rintro ⟨hm,hgap⟩
    obtain ⟨hp,hdiv,hle⟩ := gpf_spec hm
    have hrepr : k+gpf m=m := by omega
    refine ⟨gpf m, ⟨hp, ?_, ?_⟩, hrepr⟩
    · have hsub := Nat.dvd_sub hdiv (dvd_refl (gpf m))
      simpa only [hgap] using hsub
    · rw [hrepr]
  · rintro ⟨p,⟨hp,_,hgpf⟩,rfl⟩
    change 2 ≤ k+p ∧ k+p-gpf (k+p)=k
    refine ⟨?_, ?_⟩
    · have := hp.two_le
      omega
    · rw [hgpf]
      omega

end OMA.GreatestPrimeFactorCount

theorem OMA.solution : OMA.R_oeis_a354516_R1.H1 := by
  intro k
  have hcount : OMA.S_oeis_a354516.numSol k =
      {p : ℕ | p.Prime ∧ p ∣ k ∧ OMA.S_oeis_a354516.gpf (k+p)=p}.encard := by
    unfold OMA.S_oeis_a354516.numSol
    rw [OMA.GreatestPrimeFactorCount.solutions_eq_image]
    exact (show Function.Injective (fun p : ℕ => k+p) from
      fun _ _ h => Nat.add_left_cancel h).encard_image _
  rw [hcount]
  split_ifs with hk
  · subst k
    have hset :
        {p : ℕ | p.Prime ∧ p ∣ 0 ∧ OMA.S_oeis_a354516.gpf (0+p)=p} =
          {p : ℕ | p.Prime} := by
      ext p
      constructor
      · intro hp
        exact hp.1
      · intro hp
        exact ⟨hp, dvd_zero _, by
          simpa only [Nat.zero_add] using OMA.GreatestPrimeFactorCount.gpf_of_prime hp⟩
    rw [hset]
    exact Set.encard_eq_top Nat.infinite_setOfPred_prime
  · rfl
