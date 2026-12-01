import OMAReductions.R_oeis_a286297_R2

/-!
# Actual zeros of the registered A286297 triangle

This research companion uses the registered `V`, not an abstract coloring.
It imports PR #153839 pinned at commit
`64321d2420e6a528e7798e8faaebc410b3143984` (including its greedy-rule,
coordinate, nonattacking and missing-row lemmas). The coordinate conversion
below adapts that contribution's local `column_repr` argument.
The original statement's admitted `main` is never used.
-/

namespace QueenTriangleActualZeros

open OMA.S_oeis_a286297 OMA.GreedyQueens

/-- Earlier zero cells, in the registered row/column coordinates. -/
noncomputable def pastZeros (r : ℕ) : Finset (ℕ × ℤ) :=
  (((Finset.range r).product (Finset.Icc (-(r : ℤ)) r)).filter
    (fun p => |p.2| ≤ p.1 ∧ V p.1 p.2 = 0))

theorem mem_pastZeros (r : ℕ) (p : ℕ × ℤ) :
    p ∈ pastZeros r ↔ p.1 < r ∧ |p.2| ≤ p.1 ∧ V p.1 p.2 = 0 := by
  classical
  rcases p with ⟨t,c⟩
  simp only [pastZeros, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hr, _⟩, hv, hz⟩
    exact ⟨hr, hv, hz⟩
  · rintro ⟨hr, hv, hz⟩
    have hab := abs_le.mp hv
    exact ⟨⟨hr, by omega, by omega⟩, hv, hz⟩

/-- Converting a valid registered cell to the natural left-edge coordinate. -/
theorem value_repr (r : ℕ) (c : ℤ) (hc : |c| ≤ r) :
    ∃ s : ℕ, s ≤ 2*r ∧ (s : ℤ)-r=c ∧ V r c=a (r*r+s) := by
  let s := ((r : ℤ)+c).toNat
  have hab := abs_le.mp hc
  have hs : (s : ℤ) = (r : ℤ)+c := Int.toNat_of_nonneg (by omega)
  have hv : s ≤ 2*r := by omega
  refine ⟨s, hv, by omega, ?_⟩
  unfold V
  congr 1
  have h : (r : ℤ)^2+r+c = ((r*r+s : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul, hs]
    ring
  rw [h, Int.toNat_natCast]

theorem zero_origin : V 0 0 = 0 := by
  change a 0 = 0
  apply Nat.eq_zero_of_le_zero
  change sInf {v : ℕ | ∀ e ∈ fill 0, Conflict (cell 0) e.1 → e.2 ≠ v} ≤ 0
  exact Nat.sInf_le (by simp [fill])

/-- Earlier zeros cannot share a column or either diagonal with a zero. -/
theorem zero_avoids_past (r : ℕ) (c : ℤ) (hc : |c| ≤ r) (hz : V r c = 0) :
    ∀ p ∈ pastZeros r,
      c ≠ p.2 ∧ (r : ℤ)+c ≠ (p.1 : ℤ)+p.2 ∧
      (r : ℤ)-c ≠ (p.1 : ℤ)-p.2 := by
  intro p hp
  obtain ⟨ht, hv, hpz⟩ := (mem_pastZeros r p).mp hp
  obtain ⟨s, hs, hsc, hval⟩ := value_repr r c hc
  obtain ⟨u, hu, huc, hpval⟩ := value_repr p.1 p.2 hv
  have hneq := distinct_on_conflict hs hu (by omega : r ≠ p.1)
  have he : a (r*r+s) = a (p.1*p.1+u) := by rw [← hval, ← hpval, hz, hpz]
  have hnot : ¬ Conflict (r,c) p := by
    intro hconf
    apply hneq ?_ he
    simpa only [hsc, huc] using hconf
  unfold Conflict at hnot
  refine ⟨?_, ?_, ?_⟩
  · intro he
    exact hnot (Or.inr (Or.inl he))
  · intro he
    apply hnot
    right; right; right
    dsimp
    omega
  · intro he
    apply hnot
    right; right; left
    dsimp
    omega

/-- A nonzero cell has an earlier conflicting zero, in natural coordinates. -/
theorem earlier_zero_of_nonzero (r : ℕ) (c : ℤ) (hc : |c| ≤ r) (hz : V r c ≠ 0) :
    ∃ (t : ℕ) (d : ℤ), |d| ≤ (t : ℤ) ∧ (t < r ∨ t=r ∧ d<c) ∧ V t d = 0 ∧
      Conflict (r,c) (t,d) := by
  obtain ⟨s, hs, hsc, hval⟩ := value_repr r c hc
  have ha : 0 < a (r*r+s) := by rw [← hval]; omega
  obtain ⟨i, hi, hzero, hconf⟩ := previous_blocks ha
  obtain ⟨t, u, hu, rfl⟩ := unflat i
  let d : ℤ := (u : ℤ)-t
  have hvalid : |d| ≤ (t : ℤ) := by rw [abs_le]; dsimp [d]; omega
  have hord := flat_before hs hu hi
  have hv : V t d = a (t*t+u) := by
    unfold V
    congr 1
    have he : (t : ℤ)^2+t+d = ((t*t+u : ℕ) : ℤ) := by
      dsimp only [d]
      simp only [Nat.cast_add, Nat.cast_mul]
      ring
    rw [he, Int.toNat_natCast]
  refine ⟨t,d,hvalid,?_,hv.trans hzero,?_⟩
  · dsimp [d] at *
    rcases hord with ht | ⟨rfl, hu⟩
    · exact Or.inl ht
    · exact Or.inr ⟨rfl, by omega⟩
  · rw [cell_flat hs, cell_flat hu] at hconf
    simpa only [hsc] using hconf

/-- An available cell is actually zero if every valid cell to its left is
unavailable to zero. This is the exact first-available rule for `V`. -/
theorem zero_at_first_available (r : ℕ) (c : ℤ) (hc : |c| ≤ r)
    (havail : ∀ p ∈ pastZeros r,
      c ≠ p.2 ∧ (r : ℤ)+c ≠ (p.1 : ℤ)+p.2 ∧
      (r : ℤ)-c ≠ (p.1 : ℤ)-p.2)
    (hleft : ∀ d : ℤ, |d| ≤ r → d<c →
      ¬ (∀ p ∈ pastZeros r,
        d ≠ p.2 ∧ (r : ℤ)+d ≠ (p.1 : ℤ)+p.2 ∧
        (r : ℤ)-d ≠ (p.1 : ℤ)-p.2)) :
    V r c = 0 := by
  by_contra hn
  obtain ⟨t,d,hd,hord,hzero,hconf⟩ := earlier_zero_of_nonzero r c hc hn
  rcases hord with ht | ⟨rfl, hdc⟩
  · have hp : (t,d) ∈ pastZeros r := (mem_pastZeros r (t,d)).mpr ⟨ht,hd,hzero⟩
    obtain ⟨hcol,hx,hy⟩ := havail (t,d) hp
    rcases hconf with he | he | he | he
    · omega
    · exact hcol he
    · exact hy (by dsimp at he ⊢; omega)
    · exact hx (by dsimp at he ⊢; omega)
  · exact hleft d hd hdc (zero_avoids_past _ d hd hzero)

/-- The registered construction never repeats a value inside a row. -/
theorem same_row_unique (r : ℕ) (c d : ℤ) (hc : |c| ≤ r) (hd : |d| ≤ r)
    (he : V r c = V r d) : c=d := by
  have earlier {c d : ℤ} (hc : |c| ≤ r) (hd : |d| ≤ r) (hcd : c<d) :
      V r c ≠ V r d := by
    obtain ⟨s, hs, hsc, hval⟩ := value_repr r c hc
    obtain ⟨u, hu, hud, huval⟩ := value_repr r d hd
    have hsu : s<u := by omega
    have hprev : (cell (r*r+s), a (r*r+s)) ∈ fill (r*r+u) :=
      (fill_entries _ _).mpr ⟨r*r+s, by omega, rfl⟩
    have hneq := greedy_allowed (r*r+u) _ hprev (by
      rw [cell_flat hu, cell_flat hs]
      exact Or.inl rfl)
    intro he
    apply hneq
    simpa only [← hval, ← huval] using he
  have hnot₁ : ¬ c<d := fun h => earlier hc hd h he
  have hnot₂ : ¬ d<c := fun h => earlier hd hc h he.symm
  omega

theorem pastZeros_succ_of_zero (r : ℕ) (c : ℤ) (hc : |c| ≤ r) (hz : V r c = 0) :
    pastZeros (r+1) = insert (r,c) (pastZeros r) := by
  classical
  ext p
  rw [mem_pastZeros, Finset.mem_insert, mem_pastZeros]
  constructor
  · rintro ⟨hr, hv, hpz⟩
    by_cases hpr : p.1=r
    · left
      apply Prod.ext
      · exact hpr
      · have hv' : |p.2| ≤ r := by simpa only [hpr] using hv
        have hz' : V r p.2 = 0 := by simpa only [hpr] using hpz
        exact same_row_unique r p.2 c hv' hc (hz'.trans hz.symm)
    · exact Or.inr ⟨by omega, hv, hpz⟩
  · rintro (rfl | ⟨hr,hv,hpz⟩)
    · exact ⟨by omega, hc, hz⟩
    · exact ⟨by omega, hv, hpz⟩

theorem pastZeros_succ_of_blank (r : ℕ)
    (hblank : ∀ c : ℤ, |c| ≤ r → V r c ≠ 0) :
    pastZeros (r+1) = pastZeros r := by
  ext p
  rw [mem_pastZeros, mem_pastZeros]
  constructor
  · rintro ⟨hr,hv,hz⟩
    have hne : p.1 ≠ r := by
      intro he
      subst he
      exact hblank p.2 hv hz
    exact ⟨by omega, hv, hz⟩
  · rintro ⟨hr,hv,hz⟩
    exact ⟨by omega, hv, hz⟩

/-- PR #153839's blank-row result in the registered `V` coordinates. -/
theorem actual_blank_rows (k B : ℕ) :
    ∃ r ≥ B, ∀ c : ℤ, |c| ≤ r → V r c ≠ k := by
  obtain ⟨r, hr, hblank⟩ := blank_rows k B
  refine ⟨r, hr, ?_⟩
  intro c hc
  obtain ⟨s, hs, _, hval⟩ := value_repr r c hc
  have he : 2*r-(2*r-s)=s := by omega
  have hb := hblank (2*r-s) (by omega)
  rw [he] at hb
  exact hval ▸ hb

theorem pastZeros_one : pastZeros 1 = {(0, (0 : ℤ))} := by
  rw [show 1 = 0+1 from rfl, pastZeros_succ_of_zero 0 0 (by simp) zero_origin]
  simp [pastZeros]

/-- Two actual zeros sharing any queen line are the same cell. -/
theorem zero_conflict_unique (r t : ℕ) (c d : ℤ)
    (hc : |c| ≤ r) (hd : |d| ≤ t) (hzc : V r c = 0) (hzd : V t d = 0)
    (hconf : Conflict (r,c) (t,d)) : (r,c)=(t,d) := by
  by_cases hrt : r=t
  · subst t
    exact Prod.ext rfl (same_row_unique r c d hc hd (hzc.trans hzd.symm))
  · obtain ⟨s, hs, hsc, hval⟩ := value_repr r c hc
    obtain ⟨u, hu, hud, huval⟩ := value_repr t d hd
    have hneq := distinct_on_conflict hs hu hrt (by simpa only [hsc,hud] using hconf)
    exact (hneq (by rw [← hval, ← huval, hzc, hzd])).elim

end QueenTriangleActualZeros
