import Mathlib

/-!
# Limited frontier and right-strip counting components

The frontier premise in `omitted_finset_card_le` is a hypothesis, not a
proved property of the registered A286297 construction. It only implies
at most `v` omitted positive columns; it does not fill every hole.
The channel lemma is the exact finite geometric classification used in
the handwritten right-strip hitting bound. No theorem about the actual
`V` is asserted by this Mathlib-only companion.
-/

namespace QueenTriangleValueFrontier

/-- A chronological frontier bound permits at most `v` permanently omitted
positive indices. This statement does not assert that there are no omissions. -/
theorem omitted_finset_card_le (a : ℕ → ℕ) (v : ℕ)
    (ha : Function.Injective a) (hpos : ∀ j, 0 < a j)
    (hfront : ∀ j, a j ≤ j+v+1)
    (S : Finset ℕ) (hS : ∀ s ∈ S, 0<s ∧ ∀ j, a j ≠ s) :
    S.card ≤ v := by
  classical
  let N := S.sup id
  let T := (Finset.range N).image a
  have hcard : T.card = N := by
    simp only [T, Finset.card_image_of_injective _ ha, Finset.card_range]
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ht
    exact (hS s hs).2 j hj
  have hsub : S ∪ T ⊆ Finset.Icc 1 (N+v) := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | ht
    · have hle : s ≤ N := Finset.le_sup (f := id) hs
      exact Finset.mem_Icc.mpr ⟨(hS s hs).1, by omega⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
      have hjN := Finset.mem_range.mp hj
      have hb := hfront j
      exact Finset.mem_Icc.mpr ⟨hpos j, by omega⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hcard, Nat.card_Icc] at hc
  omega

/-- Every earlier off-strip column/x-diagonal attacker of the right strip
`y=s` is in one of `s + floor(s/2)` labeled predecessor channels. -/
theorem right_offstrip_channels (r t s : ℕ) (d : ℤ)
    (ht : t<r) (hd : |d| ≤ t)
    (hconf : d=(r : ℤ)-s ∨ d+(t : ℤ)=2*(r : ℤ)-s) :
    (∃ e : ℕ, 1 ≤ e ∧ e ≤ s ∧ t+e=r ∧ d=(r : ℤ)-s) ∨
    (∃ e : ℕ, 1 ≤ e ∧ 2*e ≤ s ∧ t+e=r ∧ d=(r : ℤ)-s+e) := by
  have hab := abs_le.mp hd
  let e := r-t
  have he : t+e=r := by dsimp [e]; omega
  rcases hconf with hc | hx
  · exact Or.inl ⟨e,by omega,by omega,he,hc⟩
  · exact Or.inr ⟨e,by omega,by omega,he,by omega⟩

/-- Arithmetic contradiction behind the right-strip hitting time.
The degenerate `v=s=0` case is deliberately excluded. -/
theorem right_hit_contradiction (v s H : ℕ) (hpos : 0 < v+2*s)
    (hblank : H ≤ v+2*s)
    (hmoment : (39*(v+2*s)+1)^2 - 1 ≤ 39*(39*(v+2*s)+1)*H) : False := by
  have hu := Nat.mul_le_mul_left (39*(39*(v+2*s)+1)) hblank
  have hN : 1 ≤ (39*(v+2*s)+1)^2 := by nlinarith
  have hm : (39*(v+2*s)+1)^2 ≤ 39*(39*(v+2*s)+1)*H+1 := by omega
  nlinarith

end QueenTriangleValueFrontier
