import GreatestPrimeFactorCount

/-!
An explicit five-solution witness for OEIS A354516 (Jianing Song).
Contributed by @marbin2050 with Codex assistance. The known prime-divisor
counting formulation is credited to OEIS and the R1 reduction by @dogaozden;
its independently checked proof is imported from GreatestPrimeFactorCount.
All numerical certificates below use ordinary kernel-checked proofs.
-/

namespace OMA.GreatestFactorFiveWitness

open OMA.S_oeis_a354516

local notation "K" => (4624952730176985163 : ℕ)

private lemma prime_list : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) →
    l.prod ≠ 0 ∧ l.prod.primeFactors = l.toFinset := by
  intro l
  induction l with
  | nil => simp
  | cons p l ih =>
    intro hl
    have hp := hl p (by simp)
    obtain ⟨hl0, hlf⟩ := ih (fun q hq => hl q (by simp [hq]))
    refine ⟨mul_ne_zero hp.ne_zero hl0, ?_⟩
    rw [List.prod_cons, Nat.primeFactors_mul hp.ne_zero hl0, hp.primeFactors, hlf]
    simp

theorem primeFactors_K : (K).primeFactors = {1181, 1997, 8389, 11483, 20357} := by
  have hn : K = [1181, 1997, 8389, 11483, 20357].prod := by norm_num
  rw [hn]
  exact (prime_list _ (by intro p hp; fin_cases hp <;> norm_num)).2

theorem gpf_1181 : gpf (K + 1181) = 1181 := by
  have hn : K + 1181 =
      [2, 2, 2, 3, 3, 17, 19, 47, 47, 109, 761, 919, 1181].prod := by norm_num
  unfold gpf
  rw [hn, (prime_list _ (by intro p hp; fin_cases hp <;> norm_num)).2]
  decide

theorem gpf_1997 : gpf (K + 1997) = 1997 := by
  have hn : K + 1997 =
      [2, 2, 2, 3, 5, 17, 23, 31, 43, 101, 523, 701, 1997].prod := by norm_num
  unfold gpf
  rw [hn, (prime_list _ (by intro p hp; fin_cases hp <;> norm_num)).2]
  decide

theorem gpf_8389 : gpf (K + 8389) = 8389 := by
  have hn : K + 8389 =
      [2, 2, 2, 2, 13, 17, 4567, 5081, 6719, 8389].prod := by norm_num
  unfold gpf
  rw [hn, (prime_list _ (by intro p hp; fin_cases hp <;> norm_num)).2]
  decide

theorem gpf_11483 : gpf (K + 11483) = 11483 := by
  have hn : K + 11483 =
      [2, 3, 11, 11, 13, 17, 31, 67, 601, 2011, 11483].prod := by norm_num
  unfold gpf
  rw [hn, (prime_list _ (by intro p hp; fin_cases hp <;> norm_num)).2]
  decide

theorem gpf_20357 : gpf (K + 20357) = 20357 := by
  have hn : K + 20357 =
      [2, 2, 2, 2, 3, 5, 7, 17, 47, 11027, 15349, 20357].prod := by norm_num
  unfold gpf
  rw [hn, (prime_list _ (by intro p hp; fin_cases hp <;> norm_num)).2]
  decide

theorem all_five_qualify : ∀ p ∈ ({1181, 1997, 8389, 11483, 20357} : Finset ℕ),
    gpf (K + p) = p := by
  intro p hp
  fin_cases hp
  · exact gpf_1181
  · exact gpf_1997
  · exact gpf_8389
  · exact gpf_11483
  · exact gpf_20357

theorem qualifying_primes :
    {p : ℕ | p.Prime ∧ p ∣ K ∧ gpf (K + p) = p} =
      (({1181, 1997, 8389, 11483, 20357} : Finset ℕ) : Set ℕ) := by
  ext p
  constructor
  · intro hp
    have hm : p ∈ (K).primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2.1, by norm_num⟩
    simpa only [primeFactors_K, Finset.mem_coe] using hm
  · intro hp
    have hm : p ∈ (K).primeFactors := by
      rw [primeFactors_K]
      exact hp
    exact ⟨Nat.prime_of_mem_primeFactors hm, Nat.dvd_of_mem_primeFactors hm,
      all_five_qualify p hp⟩

theorem numSol_five : numSol 4624952730176985163 = 5 := by
  rw [OMA.solution K, if_neg (by norm_num), qualifying_primes]
  rw [Set.encard_coe_eq_coe_finsetCard]
  norm_num

theorem exists_five : ∃ k : ℕ, numSol k = 5 := ⟨K, numSol_five⟩

theorem fifth_has_five : numSol (a 5) = 5 :=
  Nat.sInf_mem (show {k : ℕ | numSol k = 5}.Nonempty from exists_five)

theorem fifth_pos_and_le : 0 < a 5 ∧ a 5 ≤ 4624952730176985163 := by
  constructor
  · by_contra h
    have ha : a 5 = 0 := by omega
    have hc := fifth_has_five
    rw [ha, OMA.solution 0] at hc
    norm_num at hc
  · exact Nat.sInf_le (show K ∈ {k : ℕ | numSol k = 5} from numSol_five)

end OMA.GreatestFactorFiveWitness
