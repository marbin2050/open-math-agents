import FormalConjectures.Mathoverflow.«34145»

/-! Obstruction to a central first strip, allowing arbitrary rotation of the second tile. -/

namespace RectCoverCentral

open Mathoverflow34145 Set

noncomputable def rigidHomeomorph (s : ℝ × ℝ) (θ : Real.Angle) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := rigidMotion s θ
  invFun p := ((p.1-s.1)*θ.cos + (p.2-s.2)*θ.sin,
    -(p.1-s.1)*θ.sin + (p.2-s.2)*θ.cos)
  left_inv p := by
    have h1 := congrArg (fun z : ℝ => p.1*z) θ.cos_sq_add_sin_sq
    have h2 := congrArg (fun z : ℝ => p.2*z) θ.cos_sq_add_sin_sq
    ext <;> simp only [rigidMotion] <;> nlinarith
  right_inv p := by
    have h1 := congrArg (fun z : ℝ => (p.1-s.1)*z) θ.cos_sq_add_sin_sq
    have h2 := congrArg (fun z : ℝ => (p.2-s.2)*z) θ.cos_sq_add_sin_sq
    ext <;> simp only [rigidMotion] <;> nlinarith
  continuous_toFun := by unfold rigidMotion; fun_prop
  continuous_invFun := by fun_prop

noncomputable def rectangleHomeomorph (r : Rectangle) (hw : r.width ≠ 0) (hh : r.height ≠ 0) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  ((Homeomorph.mulLeft₀ r.width hw).prodCongr (Homeomorph.mulLeft₀ r.height hh)).trans
    (rigidHomeomorph r.start r.rotation)

lemma rectangle_image (r : Rectangle) (hw : r.width ≠ 0) (hh : r.height ≠ 0) :
    rectangleHomeomorph r hw hh '' unitSquare = r.toSet := by
  rw [Rectangle.toSet, ← Set.image_comp]
  rfl

lemma unitSquare_product : unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext p
  change (0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ↔
    ((0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1))
  tauto

lemma interior_unitSquare : interior unitSquare = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rw [unitSquare_product, interior_prod_eq, interior_Icc]

lemma rectangle_regular_closed (r : Rectangle) (hw : r.width ≠ 0) (hh : r.height ≠ 0) :
    closure (interior r.toSet) = r.toSet := by
  have hU : closure (interior unitSquare) = unitSquare := by
    rw [interior_unitSquare, closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1),
      unitSquare_product]
  calc
    closure (interior r.toSet) = closure (rectangleHomeomorph r hw hh '' interior unitSquare) := by
      rw [(rectangleHomeomorph r hw hh).image_interior, rectangle_image]
    _ = rectangleHomeomorph r hw hh '' closure (interior unitSquare) :=
      ((rectangleHomeomorph r hw hh).image_closure _).symm
    _ = r.toSet := by rw [hU, rectangle_image]

lemma rectangle_preconnected (r : Rectangle) (hw : r.width ≠ 0) (hh : r.height ≠ 0) :
    IsPreconnected r.toSet := by
  rw [← rectangle_image r hw hh, unitSquare_product]
  exact (isPreconnected_Icc.prod isPreconnected_Icc).image _
    (rectangleHomeomorph r hw hh).continuous.continuousOn

lemma rectangle_one_side (r : Rectangle) (hw : r.width ≠ 0) (hh : r.height ≠ 0)
    (t : ℝ) (hc : r.toSet ⊆ unitSquare)
    (hd : interior (Icc (0 : ℝ) 1 ×ˢ Icc t (t+1/2)) ∩ interior r.toSet = ∅) :
    (∀ p ∈ r.toSet, p.2 ≤ t) ∨ (∀ p ∈ r.toSet, t+1/2 ≤ p.2) := by
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ t ∨ t+1/2 ≤ p.2}
  have hSclosed : IsClosed S :=
    (isClosed_le continuous_snd continuous_const).union (isClosed_le continuous_const continuous_snd)
  have hint : interior r.toSet ⊆ S := by
    intro p hp
    by_contra hnot
    have hnot' : t < p.2 ∧ p.2 < t+1/2 := by
      simpa only [S, mem_ofPred_eq, not_or, not_le] using hnot
    have hpU := interior_mono hc hp
    rw [interior_unitSquare] at hpU
    have hpstrip : p ∈ interior (Icc (0 : ℝ) 1 ×ˢ Icc t (t+1/2)) := by
      rw [interior_prod_eq, interior_Icc, interior_Icc]
      exact ⟨hpU.1, hnot'⟩
    have : p ∈ (∅ : Set (ℝ × ℝ)) := hd ▸ ⟨hpstrip, hp⟩
    exact this
  have hfull : r.toSet ⊆ S := by
    rw [← rectangle_regular_closed r hw hh]
    exact closure_minimal hint hSclosed
  have hne : ∀ p ∈ r.toSet, p.2 ≠ t+1/4 := by
    intro p hp heq
    rcases hfull hp with hlow | hhigh <;> linarith
  rcases (rectangle_preconnected r hw hh).mapsTo_Ioi_or_Iio
      continuous_snd.continuousOn hne with hhigh | hlow
  · right
    intro p hp
    have hmid := hhigh hp
    rcases hfull hp with h | h
    · change t+1/4 < p.2 at hmid
      linarith
    · exact h
  · left
    intro p hp
    have hmid := hlow hp
    rcases hfull hp with h | h
    · exact h
    · change p.2 < t+1/4 at hmid
      linarith

lemma four_corners_span {s a b lo hi : ℝ}
    (h0 : lo ≤ s ∧ s ≤ hi) (h1 : lo ≤ s+a ∧ s+a ≤ hi)
    (h2 : lo ≤ s+b ∧ s+b ≤ hi) (h3 : lo ≤ s+a+b ∧ s+a+b ≤ hi) :
    |a| + |b| ≤ hi-lo := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> linarith

lemma rectangle_vertical_span (r : Rectangle) (lo hi : ℝ)
    (hband : ∀ p ∈ r.toSet, lo ≤ p.2 ∧ p.2 ≤ hi) :
    |r.width*r.rotation.sin| + |r.height*r.rotation.cos| ≤ hi-lo := by
  have corner (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
      rigidMotion r.start r.rotation (scale r.width r.height (x,y)) ∈ r.toSet :=
    ⟨_, ⟨(x,y), ⟨hx.1,hx.2,hy⟩,rfl⟩,rfl⟩
  have h0 := hband _ (corner 0 0 (by norm_num) (by norm_num))
  have h1 := hband _ (corner 1 0 (by norm_num) (by norm_num))
  have h2 := hband _ (corner 0 1 (by norm_num) (by norm_num))
  have h3 := hband _ (corner 1 1 (by norm_num) (by norm_num))
  simp only [rigidMotion, scale, mul_zero, mul_one, zero_mul, add_zero] at h0 h1 h2 h3
  exact four_corners_span h0 h1 h2 h3

lemma angle_abs_sum (θ : Real.Angle) : 1 ≤ |θ.sin| + |θ.cos| := by
  have hcircle : |θ.sin|^2 + |θ.cos|^2 = 1 := by
    rw [sq_abs, sq_abs]
    linarith [θ.cos_sq_add_sin_sq]
  by_contra h
  have hprod := mul_pos (show 0 < 1-(|θ.sin|+|θ.cos|) by linarith)
    (show 0 < 1+(|θ.sin|+|θ.cos|) by positivity)
  nlinarith [mul_nonneg (abs_nonneg θ.sin) (abs_nonneg θ.cos)]

lemma second_span (θ : Real.Angle) :
    (1/3 : ℝ) ≤ |(1/2 : ℝ)*θ.sin| + |(1/3 : ℝ)*θ.cos| ∧
      (|(1/2 : ℝ)*θ.sin| + |(1/3 : ℝ)*θ.cos| ≤ (1/3 : ℝ) → θ.sin = 0) := by
  have hsum := angle_abs_sum θ
  have hs := abs_nonneg θ.sin
  have hc := abs_nonneg θ.cos
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2),
    abs_of_pos (by norm_num : (0 : ℝ) < 1/3)]
  constructor
  · linarith
  · intro h
    have : |θ.sin| = 0 := by linarith
    exact abs_eq_zero.mp this

/-- Exact scope: the first tile has this horizontal-strip set, while the second
tile may have any rotation. The theorem does not assume a normalization lemma. -/
theorem second_tile_placement (c : Configuration) (t : ℝ)
    (hc : ∀ n, (c.rect n).toSet ⊆ unitSquare) (hp : c.IsPacking)
    (hfirst : (c.rect 0).toSet = Icc (0 : ℝ) 1 ×ˢ Icc t (t+1/2)) :
    (t ≤ 1/6 ∧ ∀ p ∈ (c.rect 1).toSet, t+1/2 ≤ p.2) ∨
      (1/3 ≤ t ∧ ∀ p ∈ (c.rect 1).toSet, p.2 ≤ t) := by
  have hw : (c.rect 1).width = (1/2 : ℝ) := by have h := c.rect_width 1; norm_num at h; exact h
  have hh : (c.rect 1).height = (1/3 : ℝ) := by have h := c.rect_height 1; norm_num at h; exact h
  have hd : interior (Icc (0 : ℝ) 1 ×ˢ Icc t (t+1/2)) ∩ interior (c.rect 1).toSet = ∅ := by
    rw [← hfirst]
    exact hp (by decide : (0 : ℕ) ≠ 1)
  rcases rectangle_one_side (c.rect 1) (by rw [hw]; norm_num) (by rw [hh]; norm_num)
      t (hc 1) hd with hbelow | habove
  · right
    refine ⟨?_, hbelow⟩
    have hspan := rectangle_vertical_span (c.rect 1) 0 t
      (fun p h => ⟨(hc 1 h).2.2.1, hbelow p h⟩)
    rw [hw,hh] at hspan
    linarith [(second_span (c.rect 1).rotation).1]
  · left
    refine ⟨?_, habove⟩
    have hspan := rectangle_vertical_span (c.rect 1) (t+1/2) 1
      (fun p h => ⟨habove p h, (hc 1 h).2.2.2⟩)
    rw [hw,hh] at hspan
    linarith [(second_span (c.rect 1).rotation).1]

theorem first_tile_not_central (c : Configuration) (t : ℝ)
    (hc : ∀ n, (c.rect n).toSet ⊆ unitSquare) (hp : c.IsPacking)
    (hfirst : (c.rect 0).toSet = Icc (0 : ℝ) 1 ×ˢ Icc t (t+1/2)) :
    t ≤ 1/6 ∨ 1/3 ≤ t := by
  exact (second_tile_placement c t hc hp hfirst).imp And.left And.left

/-- At either limiting offset, the second tile has no tilt: its long side is
horizontal. This conclusion permits both directions along that horizontal axis. -/
theorem critical_offset_second_horizontal (c : Configuration) (t : ℝ)
    (hc : ∀ n, (c.rect n).toSet ⊆ unitSquare) (hp : c.IsPacking)
    (hfirst : (c.rect 0).toSet = Icc (0 : ℝ) 1 ×ˢ Icc t (t+1/2))
    (ht : t = 1/6 ∨ t = 1/3) : (c.rect 1).rotation.sin = 0 := by
  have hw : (c.rect 1).width = (1/2 : ℝ) := by have h := c.rect_width 1; norm_num at h; exact h
  have hh : (c.rect 1).height = (1/3 : ℝ) := by have h := c.rect_height 1; norm_num at h; exact h
  apply (second_span (c.rect 1).rotation).2
  rcases second_tile_placement c t hc hp hfirst with ⟨_, habove⟩ | ⟨_, hbelow⟩
  · have hspan := rectangle_vertical_span (c.rect 1) (t+1/2) 1
      (fun p h => ⟨habove p h, (hc 1 h).2.2.2⟩)
    rw [hw,hh] at hspan
    rcases ht with ht | ht <;> rw [ht] at hspan <;> linarith
  · have hspan := rectangle_vertical_span (c.rect 1) 0 t
      (fun p h => ⟨(hc 1 h).2.2.1, hbelow p h⟩)
    rw [hw,hh] at hspan
    rcases ht with ht | ht <;> rw [ht] at hspan <;> linarith

end RectCoverCentral
