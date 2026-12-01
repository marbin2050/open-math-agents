import Mathlib

/-!
# Bounded displacement for a greedy permutation with bounded blocking

At time `t`, choose the least natural number outside the forbidden set `F t`
and the previously chosen values. If each forbidden set has at most `B`
elements, and each value is forbidden at at most `B` times, then every value
`v` occurs by time `v + B`, and the resulting permutation moves each index
by at most `B` in either direction.

This is an abstract counting result for the A286297 investigation. It does
not establish the forbidden-set bounds for the actual queen triangle, nor
does it assert eventual periodicity. The temporal bound is stated on every
finite prefix, so no additional definition of the infinite blocker set is
needed.
-/

namespace QueenTriangleMex

/-- A local bound on the forbidden set gives the upper displacement bound. -/
theorem choice_le_time_add
    (W : ℕ → ℕ) (F : ℕ → Finset ℕ) (B : ℕ)
    (hmex : ∀ t, IsLeast {v : ℕ | v ∉ F t ∪ (Finset.range t).image W} (W t))
    (hsize : ∀ t, (F t).card ≤ B) (t : ℕ) :
    W t ≤ t + B := by
  classical
  have hsub : Finset.range (W t) ⊆ F t ∪ (Finset.range t).image W := by
    intro v hv
    by_contra hnot
    have hle : W t ≤ v := (hmex t).2 hnot
    have hlt : v < W t := Finset.mem_range.mp hv
    omega
  have hcard := Finset.card_le_card hsub
  have hsum := Finset.card_union_le (F t) ((Finset.range t).image W)
  have himage := Finset.card_image_le (s := Finset.range t) (f := W)
  simp only [Finset.card_range] at hcard himage
  have hlocal := hsize t
  omega

/-- If a value can be blocked at most `B` times, it is chosen by its value
plus `B`. The local size of each forbidden set is not needed here. -/
theorem value_occurs_by
    (W : ℕ → ℕ) (F : ℕ → Finset ℕ) (B : ℕ)
    (hinj : Function.Injective W)
    (hmex : ∀ t, IsLeast {v : ℕ | v ∉ F t ∪ (Finset.range t).image W} (W t))
    (hblock : ∀ v N, ((Finset.range N).filter (fun t => v ∈ F t)).card ≤ B)
    (v : ℕ) :
    ∃ t ≤ v + B, W t = v := by
  classical
  by_contra h
  push Not at h
  let S := (Finset.range (v + B + 1)).filter (fun t => v ∉ F t)
  have hsmall : ∀ t ∈ S, W t < v := by
    intro t ht
    obtain ⟨htN, htF⟩ := Finset.mem_filter.mp ht
    have htbound : t ≤ v + B := by
      have := Finset.mem_range.mp htN
      omega
    have hnotpast : v ∉ (Finset.range t).image W := by
      intro hv
      obtain ⟨s, hs, hsev⟩ := Finset.mem_image.mp hv
      have hsbound : s ≤ v + B := by
        have := Finset.mem_range.mp hs
        omega
      exact h s hsbound hsev
    have hle : W t ≤ v := (hmex t).2
      (fun hv => (Finset.mem_union.mp hv).elim htF hnotpast)
    have hne := h t htbound
    omega
  have hsub : S.image W ⊆ Finset.range v := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_range.mpr (hsmall t ht)
  have hcard : S.card ≤ v := by
    have := Finset.card_le_card hsub
    simpa only [Finset.card_image_of_injective S hinj, Finset.card_range] using this
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := Finset.range (v + B + 1)) (fun t => v ∈ F t)
  have hblocked := hblock v (v + B + 1)
  change ((Finset.range (v + B + 1)).filter (fun t => v ∉ F t)).card ≤ v at hcard
  simp only [Finset.card_range] at hpartition
  omega

/-- The two counting hypotheses imply bounded displacement and surjectivity. -/
theorem bounded_displacement
    (W : ℕ → ℕ) (F : ℕ → Finset ℕ) (B : ℕ)
    (hinj : Function.Injective W)
    (hmex : ∀ t, IsLeast {v : ℕ | v ∉ F t ∪ (Finset.range t).image W} (W t))
    (hsize : ∀ t, (F t).card ≤ B)
    (hblock : ∀ v N, ((Finset.range N).filter (fun t => v ∈ F t)).card ≤ B) :
    Function.Surjective W ∧ ∀ t, W t ≤ t + B ∧ t ≤ W t + B := by
  constructor
  · intro v
    obtain ⟨t, _, ht⟩ := value_occurs_by W F B hinj hmex hblock v
    exact ⟨t, ht⟩
  · intro t
    refine ⟨choice_le_time_add W F B hmex hsize t, ?_⟩
    obtain ⟨s, hs, hst⟩ := value_occurs_by W F B hinj hmex hblock (W t)
    have : s = t := hinj hst
    simpa [this] using hs

end QueenTriangleMex
