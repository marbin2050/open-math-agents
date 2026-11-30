import Mathlib

namespace RectBoundarySix

structure Rect where
  x0 : ℚ
  x1 : ℚ
  y0 : ℚ
  y1 : ℚ
  deriving DecidableEq

def Rect.closed (r : Rect) (p : ℝ × ℝ) : Prop :=
  (r.x0 : ℝ) ≤ p.1 ∧ p.1 ≤ r.x1 ∧ (r.y0 : ℝ) ≤ p.2 ∧ p.2 ≤ r.y1

def Rect.interior (r : Rect) : Set (ℝ × ℝ) :=
  {p | (r.x0 : ℝ) < p.1 ∧ p.1 < r.x1 ∧ (r.y0 : ℝ) < p.2 ∧ p.2 < r.y1}

def Rect.area (r : Rect) : ℚ := (r.x1-r.x0) * (r.y1-r.y0)

def six (i : Fin 6) : Rect :=
  match i.val with
  | 0 => ⟨0,1,0,1/2⟩
  | 1 => ⟨0,1/3,1/2,1⟩
  | 2 => ⟨2/3,1,3/4,1⟩
  | 3 => ⟨4/5,1,1/2,3/4⟩
  | 4 => ⟨1/3,1/2,4/5,1⟩
  | _ => ⟨1/2,2/3,6/7,1⟩

/-- The three adjacent vertical pieces completing the six boundary rectangles. -/
def rooms (i : Fin 3) : Rect :=
  match i.val with
  | 0 => ⟨1/3,1/2,1/2,4/5⟩
  | 1 => ⟨1/2,2/3,1/2,6/7⟩
  | _ => ⟨2/3,4/5,1/2,3/4⟩

def nine (i : Fin 9) : Rect :=
  match i.val with
  | 0 => ⟨0,1,0,1/2⟩
  | 1 => ⟨0,1/3,1/2,1⟩
  | 2 => ⟨2/3,1,3/4,1⟩
  | 3 => ⟨4/5,1,1/2,3/4⟩
  | 4 => ⟨1/3,1/2,4/5,1⟩
  | 5 => ⟨1/2,2/3,6/7,1⟩
  | 6 => ⟨1/3,1/2,1/2,4/5⟩
  | 7 => ⟨1/2,2/3,1/2,6/7⟩
  | _ => ⟨2/3,4/5,1/2,3/4⟩

theorem positive_dimensions : ∀ i : Fin 9,
    0 ≤ (nine i).x0 ∧ (nine i).x0 < (nine i).x1 ∧ (nine i).x1 ≤ 1 ∧
    0 ≤ (nine i).y0 ∧ (nine i).y0 < (nine i).y1 ∧ (nine i).y1 ≤ 1 := by
  intro i
  fin_cases i <;> norm_num [nine]

theorem separation_certificate : ∀ i j : Fin 9, i ≠ j →
    (nine i).x1 ≤ (nine j).x0 ∨ (nine j).x1 ≤ (nine i).x0 ∨
    (nine i).y1 ≤ (nine j).y0 ∨ (nine j).y1 ≤ (nine i).y0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [nine]

theorem first_six : ∀ i : Fin 6, nine (i.castAdd 3) = six i := by
  intro i
  fin_cases i <;> rfl

theorem six_positive_dimensions (i : Fin 6) :
    0 ≤ (six i).x0 ∧ (six i).x0 < (six i).x1 ∧ (six i).x1 ≤ 1 ∧
    0 ≤ (six i).y0 ∧ (six i).y0 < (six i).y1 ∧ (six i).y1 ≤ 1 := by
  simpa only [first_six] using positive_dimensions (i.castAdd 3)

/-- Rectangle `i` has the two consecutive harmonic side lengths, in either orientation. -/
theorem six_harmonic_dimensions (i : Fin 6) :
    ((six i).x1 - (six i).x0 = 1 / ((i.val + 1 : ℕ) : ℚ) ∧
      (six i).y1 - (six i).y0 = 1 / ((i.val + 2 : ℕ) : ℚ)) ∨
    ((six i).x1 - (six i).x0 = 1 / ((i.val + 2 : ℕ) : ℚ) ∧
      (six i).y1 - (six i).y0 = 1 / ((i.val + 1 : ℕ) : ℚ)) := by
  fin_cases i <;> norm_num [six]

theorem nine_interiors_disjoint {i j : Fin 9} (hij : i ≠ j) :
    Disjoint (nine i).interior (nine j).interior := by
  apply Set.disjoint_left.mpr
  intro p hi hj
  obtain ⟨hi0, hi1, hi2, hi3⟩ := hi
  obtain ⟨hj0, hj1, hj2, hj3⟩ := hj
  rcases separation_certificate i j hij with h | h | h | h
  · have h' : ((nine i).x1 : ℝ) ≤ (nine j).x0 := by exact_mod_cast h
    linarith
  · have h' : ((nine j).x1 : ℝ) ≤ (nine i).x0 := by exact_mod_cast h
    linarith
  · have h' : ((nine i).y1 : ℝ) ≤ (nine j).y0 := by exact_mod_cast h
    linarith
  · have h' : ((nine j).y1 : ℝ) ≤ (nine i).y0 := by exact_mod_cast h
    linarith

theorem six_interiors_disjoint {i j : Fin 6} (hij : i ≠ j) :
    Disjoint (six i).interior (six j).interior := by
  have h : i.castAdd 3 ≠ j.castAdd 3 := by
    intro he
    apply hij
    exact Fin.ext (congrArg (fun z : Fin 9 => z.val) he)
  simpa only [first_six] using nine_interiors_disjoint h

theorem nine_cover_square (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : ∃ i : Fin 9, (nine i).closed (x,y) := by
  by_cases h0 : y ≤ 1/2
  · refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> norm_num [nine, Rect.closed] <;> linarith
  by_cases h1 : x ≤ 1/3
  · refine ⟨1, ?_, ?_, ?_, ?_⟩ <;> norm_num [nine, Rect.closed] <;> linarith
  by_cases h2 : x ≤ 1/2
  · by_cases h3 : y ≤ 4/5
    · refine ⟨6, ?_, ?_, ?_, ?_⟩ <;> norm_num [nine, Rect.closed] <;> linarith
    · refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num [nine, Rect.closed] <;> linarith
  by_cases h3 : x ≤ 2/3
  · by_cases h4 : y ≤ 6/7
    · refine ⟨7, ?_, ?_, ?_, ?_⟩ <;> norm_num [nine, Rect.closed] <;> linarith
    · refine ⟨5, ?_, ?_, ?_, ?_⟩ <;> norm_num [nine, Rect.closed] <;> linarith
  by_cases h4 : y ≤ 3/4
  · by_cases h5 : x ≤ 4/5
    · refine ⟨8, ?_, ?_, ?_, ?_⟩ <;> norm_num [nine, Rect.closed] <;> linarith
    · refine ⟨3, ?_, ?_, ?_, ?_⟩ <;> norm_num [nine, Rect.closed] <;> linarith
  · refine ⟨2, ?_, ?_, ?_, ?_⟩ <;> norm_num [nine, Rect.closed] <;> linarith

/-- Every real point of every complete outer edge is covered by one of the six. -/
theorem six_cover_boundary (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hbd : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) :
    ∃ i : Fin 6, (six i).closed (x,y) := by
  obtain ⟨i, hi⟩ := nine_cover_square x y hx0 hx1 hy0 hy1
  fin_cases i
  all_goals try first
  | exact ⟨0, hi⟩
  | exact ⟨1, hi⟩
  | exact ⟨2, hi⟩
  | exact ⟨3, hi⟩
  | exact ⟨4, hi⟩
  | exact ⟨5, hi⟩
  all_goals
    norm_num [nine, Rect.closed] at hi
    rcases hi with ⟨hi0, hi1, hi2, hi3⟩
    rcases hbd with h | h | h | h <;> linarith

theorem room_areas : ∀ i : Fin 3,
    (rooms i).area = (![1/20,5/84,1/30] : Fin 3 → ℚ) i := by
  intro i
  fin_cases i <;> norm_num [rooms, Rect.area, Matrix.cons_val_succ, Matrix.cons_val_zero]

theorem six_areas : ∀ i : Fin 6,
    (six i).area = (![1/2,1/6,1/12,1/20,1/30,1/42] : Fin 6 → ℚ) i := by
  intro i
  fin_cases i <;> norm_num [six, Rect.area, Matrix.cons_val_succ, Matrix.cons_val_zero]

theorem rooms_complete : ∀ i : Fin 3, nine (i.castAdd 6 + 6) = rooms i := by
  intro i
  fin_cases i <;> rfl

/-- Every point left uncovered by the six lies in one of the three completion rooms. -/
theorem remainder_in_rooms (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h : ¬ ∃ i : Fin 6, (six i).closed (x,y)) :
    ∃ j : Fin 3, (rooms j).closed (x,y) := by
  obtain ⟨i, hi⟩ := nine_cover_square x y hx0 hx1 hy0 hy1
  fin_cases i
  all_goals first
  | exact False.elim (h ⟨0, hi⟩)
  | exact False.elim (h ⟨1, hi⟩)
  | exact False.elim (h ⟨2, hi⟩)
  | exact False.elim (h ⟨3, hi⟩)
  | exact False.elim (h ⟨4, hi⟩)
  | exact False.elim (h ⟨5, hi⟩)
  | exact ⟨0, hi⟩
  | exact ⟨1, hi⟩
  | exact ⟨2, hi⟩

theorem total_areas : (∑ i : Fin 6, (six i).area) = 6/7 ∧
    (∑ i : Fin 3, (rooms i).area) = 1/7 ∧ (∑ i : Fin 9, (nine i).area) = 1 := by
  norm_num [Fin.sum_univ_succ, six, rooms, nine, Rect.area]

end RectBoundarySix

#print axioms RectBoundarySix.positive_dimensions
#print axioms RectBoundarySix.six_positive_dimensions
#print axioms RectBoundarySix.six_harmonic_dimensions
#print axioms RectBoundarySix.six_interiors_disjoint
#print axioms RectBoundarySix.nine_interiors_disjoint
#print axioms RectBoundarySix.six_cover_boundary
#print axioms RectBoundarySix.nine_cover_square
#print axioms RectBoundarySix.room_areas
#print axioms RectBoundarySix.six_areas
#print axioms RectBoundarySix.rooms_complete
#print axioms RectBoundarySix.remainder_in_rooms
#print axioms RectBoundarySix.total_areas
