import QueenTriangleZeros
import QueenTriangleActualEvolution

/-!
Inductive no-gap frontier for the actual zeros of A286297.
The upstream greedy-rule and blank-row results are from PR #153839;
`QueenTriangleActualZeros` supplies their exact registered-coordinate bridge.
The no-gap argument is by @marbin2050, formalized with Codex assistance.
-/

namespace QueenTriangleFrontier

open QueenTriangleZeros QueenTriangleActualZeros OMA.S_oeis_a286297

def Frontier (Q : Finset (ℕ × ℤ)) (r k : ℕ) : Prop :=
  (∀ p ∈ Q, p.1 < r) ∧ k+1 ≤ r ∧
  (∀ c : ℤ, c < 0 → ((∃ s : ℕ, (s,c) ∈ Q) ↔ -(k : ℤ) ≤ c)) ∧
  (∀ x : ℤ, 0 ≤ x → x < (r : ℤ)-k-1 → ∃ p ∈ Q, (p.1 : ℤ)+p.2 = x)

theorem frontier_one : Frontier {(0,(0 : ℤ))} 1 0 := by
  refine ⟨?_, by omega, ?_, ?_⟩
  · intro p hp
    have he := Finset.mem_singleton.mp hp
    subst p
    simp
  · intro c hc
    constructor
    · rintro ⟨s, hs⟩
      have he := congrArg Prod.snd (Finset.mem_singleton.mp hs)
      omega
    · intro he
      omega
  · intro x hx hlt
    omega

theorem frontier_step (Q Q' : Finset (ℕ × ℤ)) (r k : ℕ)
    (hF : Frontier Q r k) (hmono : Q ⊆ Q')
    (hnew : ∀ p ∈ Q', p ∉ Q →
      p.1 = r ∧ |p.2| ≤ r ∧ Available Q r p.2)
    (hfirst : Available Q r (-(k : ℤ)-1) → (r,-(k : ℤ)-1) ∈ Q') :
    ∃ k', (k'=k ∨ k'=k+1) ∧ Frontier Q' (r+1) k' := by
  rcases hF with ⟨hbefore, hk, hcols, hcover⟩
  have hbefore' : ∀ p ∈ Q', p.1 < r+1 := by
    intro p hp'
    by_cases hp : p ∈ Q
    · have h := hbefore p hp
      omega
    · have h := (hnew p hp' hp).1
      omega
  have hc : -(r : ℤ) ≤ -(k : ℤ)-1 ∧ -(k : ℤ)-1 < 0 :=
    next_negative_in_row r k hk
  by_cases hend : ∃ p ∈ Q, (p.1 : ℤ)+p.2 = (r : ℤ)-k-1
  · refine ⟨k, Or.inl rfl, hbefore', by omega, ?_, ?_⟩
    · intro c hcn
      constructor
      · rintro ⟨s, hs⟩
        by_cases hold : (s,c) ∈ Q
        · exact (hcols c hcn).mp ⟨s, hold⟩
        · have hn := hnew (s,c) hs hold
          have hf := (unique_negative_available Q r k hbefore hcols hcover c
            ⟨(abs_le.mp hn.2.1).1, hcn⟩).mp hn.2.2
          exact (hf.2 hend).elim
      · intro hle
        obtain ⟨s, hs⟩ := (hcols c hcn).mpr hle
        exact ⟨s, hmono hs⟩
    · intro x hx hlt
      by_cases he : x = (r : ℤ)-k-1
      · obtain ⟨p, hp, hpx⟩ := hend
        exact ⟨p, hmono hp, hpx.trans he.symm⟩
      · obtain ⟨p, hp, hpx⟩ := hcover x hx (by omega)
        exact ⟨p, hmono hp, hpx⟩
  · have ha : Available Q r (-(k : ℤ)-1) :=
      (unique_negative_available Q r k hbefore hcols hcover _ hc).mpr ⟨rfl, hend⟩
    have hpnew := hfirst ha
    refine ⟨k+1, Or.inr rfl, hbefore', by omega, ?_, ?_⟩
    · intro c hcn
      constructor
      · rintro ⟨s, hs⟩
        by_cases hold : (s,c) ∈ Q
        · have hh := (hcols c hcn).mp ⟨s, hold⟩
          omega
        · have hn := hnew (s,c) hs hold
          have hf := (unique_negative_available Q r k hbefore hcols hcover c
            ⟨(abs_le.mp hn.2.1).1, hcn⟩).mp hn.2.2
          omega
      · intro hle
        by_cases he : c = -(k : ℤ)-1
        · exact ⟨r, he ▸ hpnew⟩
        · have hh : -(k : ℤ) ≤ c := by omega
          obtain ⟨s, hs⟩ := (hcols c hcn).mpr hh
          exact ⟨s, hmono hs⟩
    · intro x hx hlt
      obtain ⟨p, hp, hpx⟩ := hcover x hx (by omega)
      exact ⟨p, hmono hp, hpx⟩

theorem actual_frontier_step (r k : ℕ) (hF : Frontier (pastZeros r) r k) :
    ∃ k', (k'=k ∨ k'=k+1) ∧ Frontier (pastZeros (r+1)) (r+1) k' := by
  apply frontier_step (pastZeros r) (pastZeros (r+1)) r k hF
  · intro p hp
    obtain ⟨ht, hv, hz⟩ := (mem_pastZeros r p).mp hp
    exact (mem_pastZeros (r+1) p).mpr ⟨by omega, hv, hz⟩
  · intro p hp hn
    obtain ⟨ht, hv, hz⟩ := (mem_pastZeros (r+1) p).mp hp
    have he : p.1 = r := by
      by_contra hh
      exact hn ((mem_pastZeros r p).mpr ⟨by omega, hv, hz⟩)
    refine ⟨he, by simpa only [he] using hv, ?_⟩
    exact zero_avoids_past r p.2 (by simpa only [he] using hv) (by simpa only [he] using hz)
  · intro ha
    have hc : |-(k : ℤ)-1| ≤ r := by
      rw [abs_le]
      have hh := hF.2.1
      constructor <;> omega
    apply (mem_pastZeros (r+1) (r,-(k : ℤ)-1)).mpr
    refine ⟨by omega, hc, zero_at_first_available r _ hc ha ?_⟩
    intro d hd hdc had
    have hn : d < 0 := by omega
    have hforced := (unique_negative_available (pastZeros r) r k
      hF.1 hF.2.2.1 hF.2.2.2 d ⟨(abs_le.mp hd).1, hn⟩).mp had
    omega

theorem actual_frontier_succ (n : ℕ) :
    ∃ k, Frontier (pastZeros (n+1)) (n+1) k := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pastZeros_one]
    exact frontier_one
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨k', _, hk'⟩ := actual_frontier_step (n+1) k hk
    exact ⟨k', hk'⟩

theorem actual_frontier (r : ℕ) (hr : 1 ≤ r) :
    ∃ k, Frontier (pastZeros r) r k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  exact actual_frontier_succ n

theorem frontier_card_lower (Q : Finset (ℕ × ℤ)) (r k : ℕ)
    (hF : Frontier Q r k) : r ≤ Q.card+k+1 := by
  classical
  let T := (Finset.range (r-k-1)).image (fun n : ℕ => (n : ℤ))
  have hsub : T ⊆ Q.image (fun p => (p.1 : ℤ)+p.2) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    have hn' := Finset.mem_range.mp hn
    obtain ⟨p, hp, hpx⟩ := hF.2.2.2 n (by positivity) (by have := hF.2.1; omega)
    exact Finset.mem_image.mpr ⟨p, hp, hpx⟩
  have hc := Finset.card_le_card hsub
  have hT : T.card = r-k-1 := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := by
      intro a b h
      change (a : ℤ) = (b : ℤ) at h
      exact_mod_cast h
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hi := Finset.card_image_le (s := Q) (f := fun p => (p.1 : ℤ)+p.2)
  have hb := hF.2.1
  omega

theorem missing_column_card_bound (Q : Finset (ℕ × ℤ)) (r k j : ℕ)
    (hF : Frontier Q r k) (hj : 0 < j) (hmiss : ¬ ∃ s, (s,-(j : ℤ)) ∈ Q) :
    r ≤ Q.card+j := by
  have hk : k < j := by
    by_contra hh
    apply hmiss
    exact (hF.2.2.1 (-(j : ℤ)) (by omega)).mpr (by omega)
  have hcard := frontier_card_lower Q r k hF
  omega

theorem blank_bound_if_column_missing (j : ℕ) (hj : 0 < j)
    (hmiss : ¬ ∃ r : ℕ, |-(j : ℤ)| ≤ r ∧ V r (-(j : ℤ)) = 0) (N : ℕ) :
    (QueenTriangleActualEvolution.blankRows N).card ≤ j := by
  have hsplit := QueenTriangleActualEvolution.blank_card_add_past_card N
  by_cases hN : N = 0
  · omega
  obtain ⟨k, hF⟩ := actual_frontier N (by omega)
  have hn : ¬ ∃ s, (s,-(j : ℤ)) ∈ pastZeros N := by
    rintro ⟨s, hs⟩
    obtain ⟨_, hv, hz⟩ := (mem_pastZeros N (s,-(j : ℤ))).mp hs
    exact hmiss ⟨s, hv, hz⟩
  have hb := missing_column_card_bound (pastZeros N) N k j hF hj hn
  omega

/-- Every strictly negative registered column contains zero. -/
theorem negative_column_zero (j : ℕ) (hj : 0 < j) :
    ∃ r : ℕ, |-(j : ℤ)| ≤ r ∧ V r (-(j : ℤ)) = 0 := by
  by_contra hn
  obtain ⟨N, hN⟩ := QueenTriangleActualEvolution.blank_card_unbounded (j+1)
  have hb := blank_bound_if_column_missing j hj hn N
  omega

/-- The origin and every negative column contain an actual registered zero. -/
theorem nonpositive_column_zero (c : ℤ) (hc : c ≤ 0) :
    ∃ r : ℕ, |c| ≤ r ∧ V r c = 0 := by
  by_cases hz : c = 0
  · subst c
    exact ⟨0, by simp, zero_origin⟩
  let j := (-c).toNat
  have hjc : (j : ℤ) = -c := Int.toNat_of_nonneg (by omega)
  have hj : 0 < j := by omega
  have he : -(j : ℤ) = c := by omega
  obtain ⟨r, hr, hzero⟩ := negative_column_zero j hj
  exact ⟨r, by simpa only [he] using hr, by simpa only [he] using hzero⟩

theorem nonpositive_column_unique_zero (c : ℤ) (hc : c ≤ 0) :
    ∃! r : ℕ, |c| ≤ r ∧ V r c = 0 := by
  obtain ⟨r, hr, hz⟩ := nonpositive_column_zero c hc
  refine ⟨r, ⟨hr, hz⟩, ?_⟩
  intro t ht
  have he := zero_conflict_unique t r c c ht.1 hr ht.2 hz (Or.inr (Or.inl rfl))
  exact congrArg Prod.fst he

/-- A negative zero is exactly the next new column of the frontier. -/
theorem negative_zero_frontier (r j : ℕ) (hj : 0 < j)
    (hv : |-(j : ℤ)| ≤ r) (hz : V r (-(j : ℤ)) = 0) :
    ∃ k, Frontier (pastZeros r) r k ∧ j = k+1 := by
  have hr : 1 ≤ r := by have := abs_le.mp hv; omega
  obtain ⟨k, hF⟩ := actual_frontier r hr
  have hforced := (unique_negative_available (pastZeros r) r k
    hF.1 hF.2.2.1 hF.2.2.2 (-(j : ℤ)) ⟨(abs_le.mp hv).1, by omega⟩).mp
      (zero_avoids_past r _ hv hz)
  exact ⟨k, hF, by omega⟩

theorem negative_zero_rows_lt (r s j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (hrv : |-(j : ℤ)| ≤ r) (hsv : |-(k : ℤ)| ≤ s)
    (hrz : V r (-(j : ℤ)) = 0) (hsz : V s (-(k : ℤ)) = 0)
    (hrs : r < s) : j < k := by
  obtain ⟨f, hF, hkf⟩ := negative_zero_frontier s k hk hsv hsz
  have hp : (r,-(j : ℤ)) ∈ pastZeros s := (mem_pastZeros s _).mpr ⟨hrs, hrv, hrz⟩
  have hh := (hF.2.2.1 (-(j : ℤ)) (by omega)).mp ⟨r, hp⟩
  omega

/-- The zeros of the negative columns occur in exactly the order
-1,-2,-3,..., with no gaps or inversions. -/
theorem negative_zero_order (r s j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (hrv : |-(j : ℤ)| ≤ r) (hsv : |-(k : ℤ)| ≤ s)
    (hrz : V r (-(j : ℤ)) = 0) (hsz : V s (-(k : ℤ)) = 0) :
    r < s ↔ j < k := by
  constructor
  · exact negative_zero_rows_lt r s j k hj hk hrv hsv hrz hsz
  · intro hjk
    by_contra hn
    by_cases hsr : s < r
    · have hkj := negative_zero_rows_lt s r k j hk hj hsv hrv hsz hrz hsr
      omega
    have he : s = r := by omega
    subst s
    have heq := same_row_unique r (-(j : ℤ)) (-(k : ℤ)) hrv hsv (hrz.trans hsz.symm)
    omega

end QueenTriangleFrontier
