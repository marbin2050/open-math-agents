import QueenTriangleActualZeros

/-!
# Actual row evolution and nonattacking projections

This companion supplies geometric inputs to an abstract frontier argument.
It uses the registered A286297 construction through `QueenTriangleActualZeros`
and the explicitly pinned PR #153839 dependency documented there. It does not
assume an abstract triangle agrees with `V`.
-/

namespace QueenTriangleActualEvolution

open OMA.S_oeis_a286297 QueenTriangleActualZeros

/-- Availability against the actual earlier zeros. -/
def Available (r : ℕ) (c : ℤ) : Prop :=
  ∀ p ∈ pastZeros r,
    c ≠ p.2 ∧ (r : ℤ)+c ≠ (p.1 : ℤ)+p.2 ∧
    (r : ℤ)-c ≠ (p.1 : ℤ)-p.2

private theorem conflict_contradicts_available {r t : ℕ} {c d : ℤ}
    (ha : Available r c) (hp : (t,d) ∈ pastZeros r)
    (hconf : Conflict (r,c) (t,d)) : False := by
  obtain ⟨ht, _, _⟩ := (mem_pastZeros r (t,d)).mp hp
  obtain ⟨hcol,hx,hy⟩ := ha (t,d) hp
  rcases hconf with he | he | he | he
  · omega
  · exact hcol he
  · exact hy (by dsimp at he ⊢; omega)
  · exact hx (by dsimp at he ⊢; omega)

/-- Exact first-available characterization for the registered construction. -/
theorem zero_iff_first_available (r : ℕ) (c : ℤ) (hc : |c| ≤ r) :
    V r c = 0 ↔ Available r c ∧
      ∀ d : ℤ, |d| ≤ r → d<c → ¬ Available r d := by
  constructor
  · intro hz
    refine ⟨zero_avoids_past r c hc hz, ?_⟩
    intro d hd hdc ha
    have hne : V r d ≠ 0 := by
      intro hzd
      have he := same_row_unique r d c hd hc (hzd.trans hz.symm)
      omega
    obtain ⟨t,e,he,hord,hze,hconf⟩ := earlier_zero_of_nonzero r d hd hne
    rcases hord with ht | ⟨htr, hed⟩
    · exact conflict_contradicts_available ha
        ((mem_pastZeros r (t,e)).mpr ⟨ht,he,hze⟩) hconf
    · subst t
      have hec := same_row_unique r e c he hc (hze.trans hz.symm)
      omega
  · rintro ⟨ha,hl⟩
    exact zero_at_first_available r c hc ha hl

/-- A blank row has no cell available against the earlier zeros. -/
theorem blank_iff_no_available (r : ℕ) :
    (∀ c : ℤ, |c| ≤ r → V r c ≠ 0) ↔
      ∀ c : ℤ, |c| ≤ r → ¬ Available r c := by
  constructor
  · intro hb c hc ha
    obtain ⟨t,d,hd,hord,hz,hconf⟩ := earlier_zero_of_nonzero r c hc (hb c hc)
    rcases hord with ht | ⟨htr,_⟩
    · exact conflict_contradicts_available ha
        ((mem_pastZeros r (t,d)).mpr ⟨ht,hd,hz⟩) hconf
    · subst t
      exact hb d hd hz
  · intro ha c hc hz
    exact ha c hc (zero_avoids_past r c hc hz)

/-- Complete actual row transition, including the greedy selection rule. -/
theorem row_transition (r : ℕ) :
    ((pastZeros (r+1) = pastZeros r) ∧
      (∀ c : ℤ, |c| ≤ r → V r c ≠ 0) ∧
      (∀ c : ℤ, |c| ≤ r → ¬ Available r c)) ∨
    (∃ c : ℤ, |c| ≤ r ∧ V r c = 0 ∧
      pastZeros (r+1) = insert (r,c) (pastZeros r) ∧
      Available r c ∧ ∀ d : ℤ, |d| ≤ r → d<c → ¬ Available r d) := by
  classical
  by_cases h : ∃ c : ℤ, |c| ≤ r ∧ V r c = 0
  · obtain ⟨c,hc,hz⟩ := h
    obtain ⟨ha,hl⟩ := (zero_iff_first_available r c hc).mp hz
    exact Or.inr ⟨c,hc,hz,pastZeros_succ_of_zero r c hc hz,ha,hl⟩
  · have hb : ∀ c : ℤ, |c| ≤ r → V r c ≠ 0 := by
      intro c hc hz
      exact h ⟨c,hc,hz⟩
    exact Or.inl ⟨pastZeros_succ_of_blank r hb,hb,(blank_iff_no_available r).mp hb⟩

/-- Both diagonal coordinates of an earlier zero are nonnegative and
bounded by the last row in the prefix. -/
theorem past_coordinate_bounds (r : ℕ) (p : ℕ × ℤ) (hp : p ∈ pastZeros r) :
    p.1 < r ∧
      0 ≤ (p.1 : ℤ)+p.2 ∧ (p.1 : ℤ)+p.2 ≤ 2*(r : ℤ)-2 ∧
      0 ≤ (p.1 : ℤ)-p.2 ∧ (p.1 : ℤ)-p.2 ≤ 2*(r : ℤ)-2 := by
  obtain ⟨ht,hv,_⟩ := (mem_pastZeros r p).mp hp
  have hab := abs_le.mp hv
  omega

theorem rows_injective (r : ℕ) :
    Set.InjOn (fun p : ℕ × ℤ => p.1) (pastZeros r : Set (ℕ × ℤ)) := by
  intro p hp q hq he
  obtain ⟨_,hpv,hpz⟩ := (mem_pastZeros r p).mp hp
  obtain ⟨_,hqv,hqz⟩ := (mem_pastZeros r q).mp hq
  exact zero_conflict_unique p.1 q.1 p.2 q.2 hpv hqv hpz hqz (Or.inl he)

theorem columns_injective (r : ℕ) :
    Set.InjOn (fun p : ℕ × ℤ => p.2) (pastZeros r : Set (ℕ × ℤ)) := by
  intro p hp q hq he
  obtain ⟨_,hpv,hpz⟩ := (mem_pastZeros r p).mp hp
  obtain ⟨_,hqv,hqz⟩ := (mem_pastZeros r q).mp hq
  exact zero_conflict_unique p.1 q.1 p.2 q.2 hpv hqv hpz hqz (Or.inr (Or.inl he))

theorem x_injective (r : ℕ) :
    Set.InjOn (fun p : ℕ × ℤ => (p.1 : ℤ)+p.2) (pastZeros r : Set (ℕ × ℤ)) := by
  intro p hp q hq he
  change (p.1 : ℤ)+p.2 = (q.1 : ℤ)+q.2 at he
  obtain ⟨_,hpv,hpz⟩ := (mem_pastZeros r p).mp hp
  obtain ⟨_,hqv,hqz⟩ := (mem_pastZeros r q).mp hq
  apply zero_conflict_unique p.1 q.1 p.2 q.2 hpv hqv hpz hqz
  right; right; right
  dsimp
  omega

theorem y_injective (r : ℕ) :
    Set.InjOn (fun p : ℕ × ℤ => (p.1 : ℤ)-p.2) (pastZeros r : Set (ℕ × ℤ)) := by
  intro p hp q hq he
  change (p.1 : ℤ)-p.2 = (q.1 : ℤ)-q.2 at he
  obtain ⟨_,hpv,hpz⟩ := (mem_pastZeros r p).mp hp
  obtain ⟨_,hqv,hqz⟩ := (mem_pastZeros r q).mp hq
  apply zero_conflict_unique p.1 q.1 p.2 q.2 hpv hqv hpz hqz
  right; right; left
  dsimp
  omega

theorem past_card_le (r : ℕ) : (pastZeros r).card ≤ r := by
  classical
  have hsub : (pastZeros r).image Prod.fst ⊆ Finset.range r := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr ((mem_pastZeros r p).mp hp).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (rows_injective r), Finset.card_range] at hcard
  exact hcard

/-- Rows before `r` actually missing zero in every valid cell. -/
noncomputable def blankRows (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range r).filter (fun t => ∀ c : ℤ, |c| ≤ t → V t c ≠ 0)

theorem mem_blankRows (r t : ℕ) :
    t ∈ blankRows r ↔ t<r ∧ ∀ c : ℤ, |c| ≤ t → V t c ≠ 0 := by
  classical
  simp only [blankRows, Finset.mem_filter, Finset.mem_range]

theorem blankRows_eq_sdiff (r : ℕ) :
    blankRows r = (Finset.range r) \ (pastZeros r).image Prod.fst := by
  classical
  ext t
  rw [mem_blankRows, Finset.mem_sdiff, Finset.mem_range]
  constructor
  · rintro ⟨ht,hblank⟩
    refine ⟨ht, ?_⟩
    intro him
    obtain ⟨p,hp,hpt⟩ := Finset.mem_image.mp him
    obtain ⟨_,hv,hz⟩ := (mem_pastZeros r p).mp hp
    change p.1=t at hpt
    rw [hpt] at hv hz
    exact hblank p.2 hv hz
  · rintro ⟨ht,hnot⟩
    refine ⟨ht, ?_⟩
    intro c hc hz
    apply hnot
    exact Finset.mem_image.mpr ⟨(t,c),(mem_pastZeros r (t,c)).mpr ⟨ht,hc,hz⟩,rfl⟩

/-- Exact partition into actual blank rows and the earlier zero cells. -/
theorem blank_card_add_past_card (r : ℕ) :
    (blankRows r).card + (pastZeros r).card = r := by
  classical
  have hsub : (pastZeros r).image Prod.fst ⊆ Finset.range r := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr ((mem_pastZeros r p).mp hp).1
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [← blankRows_eq_sdiff r, Finset.card_image_of_injOn (rows_injective r),
    Finset.card_range] at h
  exact h

theorem blankRows_mono {r s : ℕ} (hrs : r ≤ s) : blankRows r ⊆ blankRows s := by
  intro t ht
  obtain ⟨htr,hblank⟩ := (mem_blankRows r t).mp ht
  exact (mem_blankRows s t).mpr ⟨by omega,hblank⟩

/-- The prior qualitative blank-row theorem gives unbounded finite counts
of actual blank rows. This is enough for the qualitative frontier argument. -/
theorem blank_card_unbounded (K : ℕ) : ∃ N : ℕ, K ≤ (blankRows N).card := by
  classical
  induction K with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨N,hN⟩ := ih
    obtain ⟨r,hr,hblank⟩ := actual_blank_rows 0 N
    have hnot : r ∉ blankRows N := by
      intro hmem
      have hlt := ((mem_blankRows N r).mp hmem).1
      omega
    have hsub : insert r (blankRows N) ⊆ blankRows (r+1) := by
      rw [Finset.insert_subset_iff]
      exact ⟨(mem_blankRows (r+1) r).mpr ⟨by omega,hblank⟩,
        blankRows_mono (by omega)⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hcard
    exact ⟨r+1,by omega⟩

end QueenTriangleActualEvolution
