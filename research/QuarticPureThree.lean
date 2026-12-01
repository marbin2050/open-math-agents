import Mathlib

/-!
Checked algebraic closing steps for the pure-power-of-three subcase of A235334.
The companion note supplies the prime-factor and 3-adic input; this module
does not claim to formalize that bridge or the complete characterization.
-/

namespace QuarticPureThree

/-- The first 3-adic coefficient is forced to be exactly two. -/
theorem coefficient_two (t g d : ℝ) (u : ℤ) (ht : 3 ≤ t) (hg : 3 ≤ g)
    (hu : 0 < u) (hmod : u % 3 = 2)
    (hd : (u : ℝ)*g^2-1 ≤ d)
    (hbound : d*t^2 < 4*g^2*(t^2+1)) : u=2 := by
  have hG : 9 ≤ g^2 := by nlinarith [sq_nonneg (g-3)]
  have hT : 9 ≤ t^2 := by nlinarith [sq_nonneg (t-3)]
  have hu4 : u ≤ 4 := by
    by_contra hn
    have humin : (5 : ℝ) ≤ u := by exact_mod_cast (show (5 : ℤ) ≤ u by omega)
    have huG := mul_le_mul_of_nonneg_right humin (sq_nonneg g)
    have hd5 : 5*g^2-1 ≤ d := by linarith
    have hm := mul_le_mul_of_nonneg_right hd5 (sq_nonneg t)
    have hs : (g^2-1)*t^2 < 4*g^2 := by nlinarith only [hbound,hm]
    have hq := mul_le_mul_of_nonneg_left hT (show 0 ≤ g^2-1 by linarith)
    nlinarith only [hs,hq,hG]
  omega

theorem scale_must_be_smaller (t g d : ℝ) (ht : 3 ≤ t)
    (hg : t ≤ g^2) (hd : 2*g^2-1 ≤ d) (hd2 : d^2 ≤ 2*t^2-1) : False := by
  have hdl : 2*t-1 ≤ d := by linarith
  have hm := mul_nonneg (show 0 ≤ d-(2*t-1) by linarith)
    (show 0 ≤ d+(2*t-1) by linarith)
  nlinarith [sq_nonneg (t-3)]

/-- The remaining exponent-gap-one case forces the impossible divisor d|7. -/
theorem gap_one_impossible (g d : ℤ) (hg : 3 ≤ g)
    (hd : d=2*g^2-1 ∨ d=2*g^2+1)
    (hdiv : d ∣ 2*(3*g^2)^2-1) : False := by
  have hd17 : 17 ≤ d := by rcases hd with hd | hd <;> nlinarith [sq_nonneg (g-3)]
  have hbase : d ∣ (2*g^2)^2-1 := by
    rcases hd with rfl | rfl
    · exact ⟨2*g^2+1,by ring⟩
    · exact ⟨2*g^2-1,by ring⟩
  have htwo : d ∣ 2*(2*(3*g^2)^2-1) := dvd_mul_of_dvd_right hdiv 2
  have hnine : d ∣ 9*((2*g^2)^2-1) := dvd_mul_of_dvd_right hbase 9
  have hseven : d ∣ 7 := by
    have h := dvd_sub htwo hnine
    have he : 2*(2*(3*g^2)^2-1)-9*((2*g^2)^2-1) = 7 := by ring
    rwa [he] at h
  have hle := Int.le_of_dvd (by norm_num : (0 : ℤ)<7) hseven
  omega

/-- The two square-root equations cannot have the size forced by the
3-adic difference of squares once `t ≥ 9*g²` and `d = 2*g² ± 1`. -/
theorem large_branch_impossible (t g d q x y : ℝ)
    (hg : 3 ≤ g) (ht : 9*g^2 ≤ t)
    (hdlo : 2*g^2-1 ≤ d) (hdhi : d ≤ 2*g^2+1)
    (hqd : d ≤ q) (hprod : d*q = 2*t^2-1)
    (hx : x^2 = d+(2*t^2+1)*q) (hy : y^2 = q+(2*t^2+1)*d)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hlower : 2*t^2 ≤ g*(x+y)) : False := by
  have hG : 9 ≤ g^2 := by nlinarith [sq_nonneg (g-3)]
  have ht81 : 81 ≤ t := by nlinarith
  have hdpos : 0 < d := by nlinarith
  have hqpos : 0 < q := by linarith
  have hApos : 0 < 2*t^2-1 := by nlinarith
  have hd2 : d^2 ≤ 2*t^2-1 := by
    have h := mul_le_mul_of_nonneg_left hqd hdpos.le
    nlinarith [hprod]
  have hdx : d*x^2 = d^2+(2*t^2+1)*(2*t^2-1) := by
    calc
      d*x^2 = d*(d+(2*t^2+1)*q) := by rw [hx]
      _ = d^2+(2*t^2+1)*(d*q) := by ring
      _ = _ := by rw [hprod]
  have hdy : d*y^2 = (2*t^2-1)+(2*t^2+1)*d^2 := by
    calc
      d*y^2 = d*(q+(2*t^2+1)*d) := by rw [hy]
      _ = d*q+(2*t^2+1)*d^2 := by ring
      _ = _ := by rw [hprod]
  have hid : d*((d^2+1)*x^2-(2*t^2-1)*y^2) =
      d^4+d^2+2*(2*t^2-1) := by
    calc
      _ = (d^2+1)*(d*x^2)-(2*t^2-1)*(d*y^2) := by ring
      _ = _ := by rw [hdx,hdy]; ring
  have hratio : (2*t^2-1)*y^2 < (d^2+1)*x^2 := by
    have hpos : 0 < d^4+d^2+2*(2*t^2-1) := by positivity
    have hmul : 0 < d*((d^2+1)*x^2-(2*t^2-1)*y^2) := by rw [hid]; exact hpos
    have := (mul_pos_iff_of_pos_left hdpos).mp hmul
    linarith
  have h4d : 4*(d+1) < t := by nlinarith
  have h16 : 16*(d^2+1) < 2*t^2-1 := by
    have hmul := mul_pos (show 0 < t-4*(d+1) by linarith)
      (show 0 < t+4*(d+1) by nlinarith)
    nlinarith
  have hs := mul_le_mul_of_nonneg_right h16.le (sq_nonneg x)
  have hcomp : 16*y^2 < x^2 := by
    have hm : (2*t^2-1)*(16*y^2) < (2*t^2-1)*x^2 := by nlinarith [hratio,hs]
    exact (mul_lt_mul_iff_right₀ hApos).mp hm
  have h4y : 4*y < x :=
    (sq_lt_sq₀ (by positivity : 0 ≤ 4*y) hx0).mp (by nlinarith [hcomp])
  have hdxbound : d*x^2 ≤ (2*t^2+1)^2 := by nlinarith [hdx,hd2]
  have h17 : 17*g^2 ≤ 9*d := by nlinarith
  have h17x := mul_le_mul_of_nonneg_right h17 (sq_nonneg x)
  have hup : 17*g^2*x^2 ≤ 9*(2*t^2+1)^2 := by nlinarith [h17x,hdxbound]
  have ht2 : 81 ≤ t^2 := by nlinarith
  have hpoly : 4*(2*t^2+1)^2 < 17*t^4 := by
    have hm := mul_nonneg (show 0 ≤ t^2-81 by linarith) (sq_nonneg t)
    nlinarith
  have hsq : (2*g*x)^2 < (3*t^2)^2 := by nlinarith only [hup,hpoly]
  have h2gx : 2*g*x < 3*t^2 :=
    (sq_lt_sq₀ (by positivity : 0 ≤ 2*g*x) (by positivity : 0 ≤ 3*t^2)).mp hsq
  have h4gy : 4*g*y < g*x := by
    have := mul_lt_mul_of_pos_left h4y (show 0 < g by linarith)
    nlinarith only [this]
  nlinarith only [hlower,h4gy,h2gx,sq_nonneg t]

end QuarticPureThree
