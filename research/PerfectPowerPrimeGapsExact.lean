import PerfectPowerPrimeGaps

/-!
# Exact exceptional gaps and the adjacent-gap form of Redmond–Sun

This companion strengthens the conditional implication in PerfectPowerPrimeGaps.
The endpoint representations come from https://oeis.org/A116086 and
https://oeis.org/A116455. Explicit proper divisors certify every integer strictly
inside the ten intervals. This finite verification is unconditional; the proof
that they are all the zero rows still explicitly assumes Redmond–Sun.
-/

namespace PerfectPowerPrimeGaps

lemma exception_power_representations : exceptions =
    {(2^3,3^2),(5^2,3^3),(2^5,6^2),(11^2,5^3),(3^7,13^3),(5^5,56^2),
     (181^2,2^15),(43^3,282^2),(46^3,312^2),(22434^2,55^5)} := by decide

lemma exception_perfect (e : ℕ × ℕ) (he : e ∈ exceptions) :
    IsPerfectPower e.1 ∧ IsPerfectPower e.2 := by
  rw [exception_power_representations] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨2,3,by decide,by decide,rfl⟩,⟨3,2,by decide,by decide,rfl⟩⟩
  · exact ⟨⟨5,2,by decide,by decide,rfl⟩,⟨3,3,by decide,by decide,rfl⟩⟩
  · exact ⟨⟨2,5,by decide,by decide,rfl⟩,⟨6,2,by decide,by decide,rfl⟩⟩
  · exact ⟨⟨11,2,by decide,by decide,rfl⟩,⟨5,3,by decide,by decide,rfl⟩⟩
  · exact ⟨⟨3,7,by decide,by decide,rfl⟩,⟨13,3,by decide,by decide,rfl⟩⟩
  · exact ⟨⟨5,5,by decide,by decide,rfl⟩,⟨56,2,by decide,by decide,rfl⟩⟩
  · exact ⟨⟨181,2,by decide,by decide,rfl⟩,⟨2,15,by decide,by decide,rfl⟩⟩
  · exact ⟨⟨43,3,by decide,by decide,rfl⟩,⟨282,2,by decide,by decide,rfl⟩⟩
  · exact ⟨⟨46,3,by decide,by decide,rfl⟩,⟨312,2,by decide,by decide,rfl⟩⟩
  · exact ⟨⟨22434,2,by decide,by decide,rfl⟩,⟨55,5,by decide,by decide,rfl⟩⟩

set_option maxHeartbeats 800000 in
/-- Every integer strictly inside each listed exceptional interval is composite. -/
lemma exception_prime_free (e : ℕ × ℕ) (he : e ∈ exceptions) :
    ¬∃ p : ℕ, p.Prime ∧ e.1 < p ∧ p < e.2 := by
  have hb : ∀ e ∈ exceptions, e.2-e.1 ≤ 19 := by decide
  have cert : ∀ e ∈ exceptions, ∀ j : Fin 19,
      e.1+j.val+1 < e.2 →
      ∃ d ∈ ([2,3,5,7,11,13,19,23,29,31,53,83,127,131,281,311,16519] : List ℕ),
        1 < d ∧ d < e.1+j.val+1 ∧ d ∣ e.1+j.val+1 := by decide +kernel
  rintro ⟨p,hp,hlo,hhi⟩
  let j : Fin 19 := ⟨p-e.1-1,by have := hb e he; omega⟩
  have hj : e.1+j.val+1=p := by dsimp [j]; omega
  obtain ⟨d,_,hd1,hdp,hdiv⟩ := cert e he j (by rw [hj]; exact hhi)
  rw [hj] at hdp hdiv
  rcases (Nat.dvd_prime hp).mp hdiv with h|h <;> omega

private lemma pp_surj {x : ℕ} (hx : IsPerfectPower x) : ∃ n : ℕ, pp n=x :=
  Nat.subset_range_nth hx

private lemma chain_impossible :
    ∀ e ∈ exceptions, ∀ f ∈ exceptions, e.2 ≠ f.1 := by decide

private lemma prime_free_count_eq {x y : ℕ} (hxy : x ≤ y) (hy : IsPerfectPower y)
    (hnone : ¬∃ p : ℕ, p.Prime ∧ x < p ∧ p < y) :
    Nat.primeCounting y=Nat.primeCounting x := by
  have hmono := Nat.monotone_primeCounting hxy
  by_contra h
  have hlt : Nat.count Nat.Prime (x+1) < Nat.count Nat.Prime (y+1) := by
    change Nat.primeCounting x < Nat.primeCounting y
    omega
  obtain ⟨p,⟨hxp,hpy⟩,hp⟩ := Nat.exists_of_count_lt_count hlt
  have hle : p ≤ y := by omega
  rcases lt_or_eq_of_le hle with hlt|rfl
  · exact hnone ⟨p,hp,by omega,hlt⟩
  · exact perfect_not_prime hy hp

/-- Under Redmond–Sun, a prime-free interval between nonunit perfect powers
cannot contain a third perfect power. -/
theorem prime_free_consecutive (hRS : RedmondSun) {x y : ℕ}
    (hx : IsPerfectPower x) (hy : IsPerfectPower y) (hx1 : 1 < x) (hxy : x < y)
    (hnone : ¬∃ p : ℕ, p.Prime ∧ x < p ∧ p < y) :
    ∃ n : ℕ, pp n=x ∧ pp (n+1)=y := by
  obtain ⟨n,hn⟩ := pp_surj hx
  have hnext : x < pp (n+1) := hn ▸ pp_strictMono (show n < n+1 by omega)
  have hle : pp (n+1) ≤ y := by
    by_contra! h
    have hh := Nat.le_nth_of_lt_nth_succ h hy
    change y ≤ pp n at hh
    omega
  refine ⟨n,hn,?_⟩
  by_contra hne
  have hlt : pp (n+1) < y := by omega
  have hfirst : (x,pp (n+1)) ∈ exceptions :=
    hRS _ _ hx (pp_perfect _) hx1 hnext (by
      rintro ⟨p,hp,hxp,hpn⟩
      exact hnone ⟨p,hp,hxp,hpn.trans hlt⟩)
  have hsecond : (pp (n+1),y) ∈ exceptions :=
    hRS _ _ (pp_perfect _) hy (by omega) hlt (by
      rintro ⟨p,hp,hnp,hpy⟩
      exact hnone ⟨p,hp,hnext.trans hnp,hpy⟩)
  exact chain_impossible _ hfirst _ hsecond rfl

/-- Each listed pair really gives a zero row, assuming Redmond–Sun. -/
theorem exception_zero_row (hRS : RedmondSun) (e : ℕ × ℕ) (he : e ∈ exceptions) :
    ∃ n : ℕ, pp n=e.1 ∧ pp (n+1)=e.2 ∧ A n 1=0 := by
  have hp := exception_perfect e he
  have bounds : ∀ e ∈ exceptions, 1 < e.1 ∧ e.1 < e.2 := by decide
  have hb := bounds e he
  obtain ⟨n,hn,hn1⟩ := prime_free_consecutive hRS hp.1 hp.2 hb.1 hb.2
    (exception_prime_free e he)
  refine ⟨n,hn,hn1,?_⟩
  have hc := prime_free_count_eq hb.2.le hp.2 (exception_prime_free e he)
  simp only [A,hn,hn1,hc,Nat.sub_self]

/-- Exactly the ten listed ordered pairs are zero single-step gaps, under RS. -/
theorem zero_gap_pairs_eq (hRS : RedmondSun) :
    (fun n => (pp n,pp (n+1))) '' {n : ℕ | A n 1=0} = (exceptions : Set (ℕ × ℕ)) := by
  ext e
  constructor
  · rintro ⟨n,hn,rfl⟩
    exact zero_gap_exception hRS n hn
  · intro he
    obtain ⟨n,hn,hn1,hz⟩ := exception_zero_row hRS e he
    exact ⟨n,hz,by change (pp n,pp (n+1))=e; rw [hn,hn1]⟩

/-- Redmond–Sun implies exactly ten zero first-column entries. -/
theorem exactly_ten_zero_gaps (hRS : RedmondSun) : {n : ℕ | A n 1=0}.ncard=10 := by
  have hinj : Function.Injective (fun n => (pp n,pp (n+1))) := by
    intro n m h
    exact pp_strictMono.injective (congrArg Prod.fst h)
  rw [← Set.ncard_image_of_injective {n : ℕ | A n 1=0} hinj,
    zero_gap_pairs_eq hRS,Set.ncard_coe_finset]
  decide

/-- The global conjecture is equivalent to checking just adjacent gaps of the
actual perfect-power enumeration. No numerical enumeration indices are needed. -/
theorem redmondSun_iff_adjacent : RedmondSun ↔
    ∀ n : ℕ, A n 1=0 → (pp n,pp (n+1)) ∈ exceptions := by
  constructor
  · exact fun hRS n hn => zero_gap_exception hRS n hn
  · intro hlocal x y hx hy hx1 hxy hnone
    obtain ⟨n,hn⟩ := pp_surj hx
    obtain ⟨m,hm⟩ := pp_surj hy
    have hnm : n < m := pp_strictMono.lt_iff_lt.mp (by rw [hn,hm]; exact hxy)
    have zero (j : ℕ) (hnj : n ≤ j) (hjm : j+1 ≤ m) : A j 1=0 := by
      have hlo : x ≤ pp j := hn ▸ pp_strictMono.monotone hnj
      have hhi : pp (j+1) ≤ y := hm ▸ pp_strictMono.monotone hjm
      have hpnone : ¬∃ p : ℕ, p.Prime ∧ pp j < p ∧ p < pp (j+1) := by
        rintro ⟨p,hp,hjp,hpj⟩
        exact hnone ⟨p,hp,lt_of_le_of_lt hlo hjp,lt_of_lt_of_le hpj hhi⟩
      have hc := prime_free_count_eq (pp_strictMono.monotone (show j ≤ j+1 by omega))
        (pp_perfect _) hpnone
      simp only [A,hc,Nat.sub_self]
    by_cases h : m=n+1
    · have hny : pp (n+1)=y := by rw [← h]; exact hm
      simpa only [hn,hny] using hlocal n (zero n le_rfl (by omega))
    · exact False.elim (chain_impossible _ (hlocal n (zero n le_rfl (by omega)))
        _ (hlocal (n+1) (zero (n+1) (by omega) (by omega))) rfl)

end PerfectPowerPrimeGaps
