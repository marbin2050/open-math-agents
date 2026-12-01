import QueenTriangleFrontier

/-!
Three-coordinate packing bound for actual A286297 zeros. The construction
and nonattacking inputs are the pinned PR #153839 and its coordinate bridge.
-/

namespace QueenTriangleDeadline

open QueenTriangleActualZeros QueenTriangleActualEvolution OMA.S_oeis_a286297

private theorem positive_integer_sum (S : Finset ℤ) (hS : ∀ a ∈ S, 0 < a) :
    (S.card : ℤ) * (S.card + 1) ≤ 2 * ∑ a ∈ S, a := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have ha := hS a (Finset.mem_insert_self a S)
    have hpos : ∀ b ∈ S, 0 < b := fun b hb => hS b (Finset.mem_insert_of_mem hb)
    have hnot : a ∉ S := by intro h; exact lt_irrefl a (hmax a h)
    have hsub : S ⊆ Finset.Icc 1 (a-1) := by
      intro b hb
      exact Finset.mem_Icc.mpr ⟨by have := hpos b hb; omega,
        by have := hmax b hb; omega⟩
    have hcard : (S.card : ℤ) ≤ a-1 := by
      have h := Finset.card_le_card hsub
      have hi := Int.card_Icc_of_le 1 (a-1) (show (1 : ℤ) ≤ a-1+1 by omega)
      have hz : (S.card : ℤ) ≤ (Finset.Icc 1 (a-1)).card := by exact_mod_cast h
      omega
    have hs := ih hpos
    rw [Finset.card_insert_of_notMem hnot, Finset.sum_insert hnot]
    push_cast
    nlinarith

private theorem injective_positive_sum {α : Type*} (S : Finset α) (f : α → ℤ)
    (hinj : Set.InjOn f (S : Set α)) (hpos : ∀ a ∈ S, 0 < f a) :
    (S.card : ℤ) * (S.card + 1) ≤ 2 * ∑ a ∈ S, f a := by
  classical
  have h := positive_integer_sum (S.image f) (by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hpos a ha)
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at h
  exact h

/-- Three independent positive coordinates force the sharp packing bound. -/
theorem packing_bound (S : Finset (ℕ × ℤ)) (T : ℤ)
    (hc : ∀ p ∈ S, 0 < p.2)
    (hy : ∀ p ∈ S, 0 < (p.1 : ℤ)-p.2)
    (hx : ∀ p ∈ S, (p.1 : ℤ)+p.2 ≤ T)
    (hic : Set.InjOn (fun p : ℕ × ℤ => p.2) (S : Set (ℕ × ℤ)))
    (hiy : Set.InjOn (fun p : ℕ × ℤ => (p.1 : ℤ)-p.2) (S : Set (ℕ × ℤ)))
    (hix : Set.InjOn (fun p : ℕ × ℤ => (p.1 : ℤ)+p.2) (S : Set (ℕ × ℤ)))
    (hne : 0 < S.card) : 2*(S.card : ℤ)+1 ≤ T := by
  have h1 := injective_positive_sum S (fun p => p.2) hic hc
  have h2 := injective_positive_sum S (fun p => (p.1 : ℤ)-p.2) hiy hy
  have h3 := injective_positive_sum S (fun p => T+1-((p.1 : ℤ)+p.2)) (by
    intro p hp q hq he
    exact hix hp hq (by dsimp at he ⊢; omega)) (by
    intro p hp
    have h := hx p hp
    omega)
  have hsum : 2*(∑ p ∈ S, p.2)+(∑ p ∈ S, ((p.1 : ℤ)-p.2))+
      (∑ p ∈ S, (T+1-((p.1 : ℤ)+p.2))) = (S.card : ℤ)*(T+1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp only [show ∀ p : ℕ × ℤ,
      2*p.2+((p.1 : ℤ)-p.2)+(T+1-((p.1 : ℤ)+p.2)) = T+1 from fun p => by ring]
    simp
  have hq : (0 : ℤ) < S.card := by exact_mod_cast hne
  have hmul : (S.card : ℤ)*(2*(S.card : ℤ)+1) ≤ (S.card : ℤ)*T := by
    nlinarith
  exact (mul_le_mul_iff_right₀ hq).mp hmul

/-- The actual no-gap frontier cannot persist past these linear bounds. -/
theorem frontier_row_bound (r k : ℕ) (hr : 1 ≤ r)
    (hF : QueenTriangleFrontier.Frontier (pastZeros r) r k) :
    (k=0 → r≤2) ∧ (0<k → r≤3*k+1) := by
  classical
  by_cases hsmall : r < k+2
  · constructor <;> intro hk <;> omega
  let T : ℕ := r-k-2
  have hT : (T : ℤ) = (r : ℤ)-k-2 := by dsimp [T]; omega
  let L := (pastZeros r).filter (fun p => (p.1 : ℤ)+p.2 ≤ T)
  let S := L.filter (fun p => 0 < p.2)
  let B := L.filter (fun p => ¬ 0 < p.2)
  have hLQ : L ⊆ pastZeros r := Finset.filter_subset _ _
  have hSL : S ⊆ L := Finset.filter_subset _ _
  have hBL : B ⊆ L := Finset.filter_subset _ _
  have hSQ : S ⊆ pastZeros r := Finset.Subset.trans hSL hLQ
  have hBQ : B ⊆ pastZeros r := Finset.Subset.trans hBL hLQ
  have hsplit : S.card+B.card=L.card :=
    Finset.card_filter_add_card_filter_not (s := L) (fun p => 0 < p.2)
  have hcover : T+1 ≤ L.card := by
    have hsub : Finset.Icc (0 : ℤ) T ⊆ L.image (fun p => (p.1 : ℤ)+p.2) := by
      intro x hx
      obtain ⟨hx0,hxT⟩ := Finset.mem_Icc.mp hx
      obtain ⟨p,hp,hpx⟩ := hF.2.2.2 x hx0 (by omega)
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,by omega⟩,hpx⟩
    have hi := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (by
      intro p hp q hq he
      exact x_injective r (hLQ hp) (hLQ hq) he)] at hi
    have hz : ((Finset.Icc (0 : ℤ) T).card : ℤ) ≤ L.card := by exact_mod_cast hi
    have hc := Int.card_Icc_of_le 0 (T : ℤ) (by omega)
    omega
  have hnonpos : B.card ≤ k+1 := by
    have hsub : B.image Prod.snd ⊆ Finset.Icc (-(k : ℤ)) 0 := by
      intro c hc
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
      have hcn := (Finset.mem_filter.mp hp).2
      have hlo : -(k : ℤ) ≤ p.2 := by
        by_cases hn : p.2 < 0
        · exact (hF.2.2.1 p.2 hn).mp ⟨p.1,hBQ hp⟩
        · omega
      exact Finset.mem_Icc.mpr ⟨hlo,by omega⟩
    have hi := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (by
      intro p hp q hq he
      exact columns_injective r (hBQ hp) (hBQ hq) he)] at hi
    have hz : (B.card : ℤ) ≤ (Finset.Icc (-(k : ℤ)) 0).card := by exact_mod_cast hi
    have hc := Int.card_Icc_of_le (-(k : ℤ)) 0 (by omega)
    omega
  have hcount : T ≤ S.card+k := by omega
  have hpack (hs : 0 < S.card) : 2*(S.card : ℤ)+1 ≤ T := by
    apply packing_bound S T (fun p hp => (Finset.mem_filter.mp hp).2) ?_ ?_ ?_ ?_ ?_ hs
    · intro p hp
      have hq := hSQ hp
      have hbound := past_coordinate_bounds r p hq
      have hy0 : (p.1 : ℤ)-p.2 ≠ 0 := by
        intro he
        have ho : (0,(0 : ℤ)) ∈ pastZeros r :=
          (mem_pastZeros r _).mpr ⟨by omega,by simp,zero_origin⟩
        have hp0 := y_injective r hq ho (by simpa using he)
        have hc := congrArg Prod.snd hp0
        have hpplus := (Finset.mem_filter.mp hp).2
        omega
      omega
    · intro p hp
      exact (Finset.mem_filter.mp (hSL hp)).2
    · intro p hp q hq he
      exact columns_injective r (hSQ hp) (hSQ hq) he
    · intro p hp q hq he
      exact y_injective r (hSQ hp) (hSQ hq) he
    · intro p hp q hq he
      exact x_injective r (hSQ hp) (hSQ hq) he
  constructor
  · intro hk
    by_cases hs : S.card=0
    · omega
    · have hp := hpack (by omega)
      omega
  · intro hk
    by_cases hs : S.card=0
    · omega
    · have hp := hpack (by omega)
      omega

/-- Every negative column from -2 onward receives zero by row 3j-2. -/
theorem negative_column_deadline (j : ℕ) (hj : 2 ≤ j) :
    ∃ r : ℕ, r ≤ 3*j-2 ∧ |-(j : ℤ)| ≤ r ∧ V r (-(j : ℤ)) = 0 := by
  obtain ⟨k,hF⟩ := QueenTriangleFrontier.actual_frontier (3*j-1) (by omega)
  have hb := frontier_row_bound (3*j-1) k (by omega) hF
  have hjk : j ≤ k := by
    by_contra hn
    by_cases hk : k=0
    · have := hb.1 hk
      omega
    · have := hb.2 (by omega)
      omega
  obtain ⟨r,hr⟩ := (hF.2.2.1 (-(j : ℤ)) (by omega)).mpr (by omega)
  obtain ⟨hlt,hv,hz⟩ := (mem_pastZeros (3*j-1) _).mp hr
  exact ⟨r,by omega,hv,hz⟩

/-- The exceptional first negative-column zero is exactly at row 2. -/
theorem first_negative_zero : V 2 (-1) = 0 := by
  obtain ⟨k,hF⟩ := QueenTriangleFrontier.actual_frontier 3 (by omega)
  have hk : 1 ≤ k := by
    by_contra hn
    have hb := (frontier_row_bound 3 k (by omega) hF).1 (by omega)
    omega
  obtain ⟨r,hr⟩ := (hF.2.2.1 (-1) (by omega)).mpr (by omega)
  obtain ⟨hlt,hv,hz⟩ := (mem_pastZeros 3 _).mp hr
  have he : r=2 := by
    have hrpos : 1 ≤ r := by have := abs_le.mp hv; omega
    by_contra hn
    have hr1 : r=1 := by omega
    subst r
    have he := zero_conflict_unique 1 0 (-1) 0 hv (by simp) hz zero_origin
      (Or.inr (Or.inr (Or.inr (by norm_num))))
    have := congrArg Prod.fst he
    omega
  simpa only [he] using hz

/-- The unique actual zero in column -j satisfies the improved deadline. -/
theorem negative_zero_row_le (r j : ℕ) (hj : 2 ≤ j)
    (hv : |-(j : ℤ)| ≤ r) (hz : V r (-(j : ℤ)) = 0) : r ≤ 3*j-2 := by
  obtain ⟨s,hs,hsv,hsz⟩ := negative_column_deadline j hj
  have he := zero_conflict_unique r s _ _ hv hsv hz hsz (Or.inr (Or.inl rfl))
  have hrs := congrArg Prod.fst he
  omega

theorem first_negative_zero_iff (r : ℕ) (hv : |(-1 : ℤ)| ≤ r) :
    V r (-1) = 0 ↔ r=2 := by
  constructor
  · intro hz
    have he := zero_conflict_unique r 2 (-1) (-1) hv (by norm_num) hz
      first_negative_zero (Or.inr (Or.inl rfl))
    exact congrArg Prod.fst he
  · rintro rfl
    exact first_negative_zero

end QueenTriangleDeadline
