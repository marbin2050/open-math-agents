import QuarticPureThree
import QuarticInertUpper
import QuarticThreeValuation

/-!
Complete characterization of the A235334 factor-pair property at
`n = 4*(3^e)^4-1`, for every positive e. The lower-factor argument is
assembled from the independent 3-adic input and real-algebraic estimates;
the upper-factor theorem applies directly. No admitted conjecture is used.
-/

namespace QuarticPureThreeComplete

lemma normalized_product (t : ℕ) :
    (2*t^2-1)*(2*t^2+1)=4*t^4-1 := by
  have h := (Nat.sq_sub_sq (2*t^2) 1).symm
  have he : (2*t^2)^2=4*t^4 := by ring
  simpa only [one_pow,he,Nat.mul_comm] using h

/-- Cauchy's inequality converts the valuation-forced lower bound on x+y
into a bound on the first coefficient of the divisor. -/
lemma initial_size_bound (t g d q x y : ℝ) (ht : 3 ≤ t) (hg : 3 ≤ g)
    (hd : 0 < d) (hqd : d ≤ q) (hprod : d*q=2*t^2-1)
    (hx : x^2=d+(2*t^2+1)*q) (hy : y^2=q+(2*t^2+1)*d)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hlower : 2*t^2 ≤ g*(x+y)) : d*t^2 < 4*g^2*(t^2+1) := by
  have hsq : 4*t^4 ≤ g^2*(x+y)^2 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ 2*t^2)
      (by positivity : 0 ≤ g*(x+y))).mpr hlower
    nlinarith only [h]
  have hsum : (x+y)^2 ≤ 4*(t^2+1)*(d+q) := by
    nlinarith only [hx,hy,sq_nonneg (x-y)]
  have hdc : d*(d+q) ≤ 2*(2*t^2-1) := by
    have h := mul_le_mul_of_nonneg_left hqd hd.le
    nlinarith only [h,hprod]
  have hs := mul_le_mul_of_nonneg_left hsum hd.le
  have hc := mul_le_mul_of_nonneg_left hdc
    (show 0 ≤ 4*(t^2+1) by positivity)
  have hupper : d*(x+y)^2 < 16*(t^2+1)*t^2 := by
    nlinarith only [hs,hc,sq_nonneg t]
  have hlo := mul_le_mul_of_nonneg_left hsq hd.le
  have hup := mul_lt_mul_of_pos_left hupper (show 0 < g^2 by nlinarith [sq_nonneg (g-3)])
  have htpos : 0 < 4*t^2 := by nlinarith [sq_nonneg (t-3)]
  have hm : (4*t^2)*(d*t^2) < (4*t^2)*(4*g^2*(t^2+1)) := by
    nlinarith only [hlo,hup]
  exact (mul_lt_mul_iff_right₀ htpos).mp hm

lemma upper_prime (e : ℕ)
    (P : ∀ a b : ℕ, 0<a → 0<b →
      a*b=(2*(3^e)^2-1)*(2*(3^e)^2+1) → IsSquare (a+b)) :
    (2*(3^e)^2+1).Prime := by
  apply QuarticInertUpper.upper_prime (3^e) (by positivity) ?_ P
  intro p hp hpd
  have h3 : p ∣ 3 := hp.dvd_of_dvd_pow hpd
  rcases Nat.prime_three.eq_one_or_self_of_dvd p h3 with he | he
  · have := hp.one_lt
    omega
  · subst p
    norm_num

private lemma prime_product_sum_left (t a b : ℕ) (ht : 0<t)
    (hA : (2*t^2-1).Prime) (hB : (2*t^2+1).Prime)
    (hab : a*b=(2*t^2-1)*(2*t^2+1)) (hdiv : 2*t^2-1 ∣ a) : IsSquare (a+b) := by
  obtain ⟨c,hc⟩ := hdiv
  have hcB : c*b=2*t^2+1 := by
    apply Nat.eq_of_mul_eq_mul_left hA.pos
    calc
      (2*t^2-1)*(c*b) = ((2*t^2-1)*c)*b := by ring
      _ = a*b := by rw [← hc]
      _ = _ := hab
  have hcdiv : c ∣ 2*t^2+1 := ⟨b,hcB.symm⟩
  rcases hB.eq_one_or_self_of_dvd c hcdiv with h1 | h1
  · have ha : a=2*t^2-1 := by simpa [h1] using hc
    have hb : b=2*t^2+1 := by simpa [h1] using hcB
    refine ⟨2*t,?_⟩
    have hbase : 1 ≤ 2*t^2 := by nlinarith
    rw [ha,hb]
    nlinarith [Nat.sub_add_cancel hbase]
  · have hb : b=1 := by
      apply Nat.eq_of_mul_eq_mul_left hB.pos
      simpa [h1] using hcB
    refine ⟨2*t^2,?_⟩
    have hbase : 1 ≤ 2*t^2 := by nlinarith
    rw [hb] at hab ⊢
    nlinarith [Nat.sub_add_cancel hbase]

/-- The prime-factor converse is valid for every positive t. -/
lemma pair_squares_of_primes (t : ℕ) (ht : 0<t)
    (hA : (2*t^2-1).Prime) (hB : (2*t^2+1).Prime) :
    ∀ a b : ℕ, 0<a → 0<b →
      a*b=(2*t^2-1)*(2*t^2+1) → IsSquare (a+b) := by
  intro a b _ _ hab
  have hdiv : 2*t^2-1 ∣ a*b := by rw [hab]; exact dvd_mul_right _ _
  rcases hA.dvd_mul.mp hdiv with ha | hb
  · exact prime_product_sum_left t a b ht hA hB hab ha
  · have h := prime_product_sum_left t b a ht hA hB (by simpa [Nat.mul_comm] using hab) hb
    simpa [Nat.add_comm] using h

lemma arithmetic_contradiction (e t d q x y h g u : ℕ)
    (ht : t=3^e) (ht3 : 3≤t) (hd : 0<d)
    (hh2 : 2≤h) (hheven : h%2=0) (hg : g=3^(h/2))
    (hu : 0<u) (humod : u%3=2)
    (hdu : d+1=u*g^2 ∨ d=u*g^2+1)
    (hd2 : d^2≤2*t^2-1) (hqd : d≤q) (hprod : d*q=2*t^2-1)
    (hx : x^2=d+(2*t^2+1)*q) (hy : y^2=q+(2*t^2+1)*d)
    (hlower : 2*t^2≤g*(x+y)) : False := by
  have hg3 : 3≤g := by
    calc
      3 = 3^1 := by norm_num
      _ ≤ 3^(h/2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = g := hg.symm
  have hgp : g^2=3^h := by
    rw [hg,← pow_mul]
    congr 1
    omega
  have hbase : 1≤2*t^2 := by nlinarith
  have hprodplus : d*q+1=2*t^2 := by omega
  have htR : (3 : ℝ)≤t := by exact_mod_cast ht3
  have hgR : (3 : ℝ)≤g := by exact_mod_cast hg3
  have hdR : (0 : ℝ)<d := by exact_mod_cast hd
  have hqdR : (d : ℝ)≤q := by exact_mod_cast hqd
  have hprodR : (d : ℝ)*q=2*(t : ℝ)^2-1 := by
    have hz : (d : ℝ)*q+1=2*(t : ℝ)^2 := by exact_mod_cast hprodplus
    linarith
  have hxR : (x : ℝ)^2=d+(2*(t : ℝ)^2+1)*q := by exact_mod_cast hx
  have hyR : (y : ℝ)^2=q+(2*(t : ℝ)^2+1)*d := by exact_mod_cast hy
  have hlowerR : 2*(t : ℝ)^2≤(g : ℝ)*(x+y) := by exact_mod_cast hlower
  have hduR : (u : ℝ)*(g : ℝ)^2-1≤d := by
    rcases hdu with hn | hp
    · have hz : (d : ℝ)+1=(u : ℝ)*(g : ℝ)^2 := by exact_mod_cast hn
      linarith
    · have hz : (d : ℝ)=(u : ℝ)*(g : ℝ)^2+1 := by exact_mod_cast hp
      linarith
  have hbound := initial_size_bound t g d q x y htR hgR hdR hqdR hprodR hxR hyR
    (by positivity) (by positivity) hlowerR
  have huZ : (0 : ℤ)<u := by exact_mod_cast hu
  have humodZ : (u : ℤ)%3=2 := by exact_mod_cast humod
  have hu2Z := QuarticPureThree.coefficient_two t g d (u : ℤ) htR hgR huZ humodZ
    (by simpa only [Int.cast_natCast] using hduR) hbound
  have hu2 : u=2 := by exact_mod_cast hu2Z
  subst u
  have hdl : 2*g^2≤d+1 := by rcases hdu with hn | hp <;> omega
  have hdu' : d≤2*g^2+1 := by rcases hdu with hn | hp <;> omega
  have hdlR : 2*(g : ℝ)^2-1≤d := by
    have hz : 2*(g : ℝ)^2≤(d : ℝ)+1 := by exact_mod_cast hdl
    linarith
  have hduR' : (d : ℝ)≤2*(g : ℝ)^2+1 := by exact_mod_cast hdu'
  have hd2R : (d : ℝ)^2≤2*(t : ℝ)^2-1 := by
    have hz : d^2+1≤2*t^2 := by omega
    have hzR : (d : ℝ)^2+1≤2*(t : ℝ)^2 := by exact_mod_cast hz
    linarith
  have hhe : h<e := by
    by_contra hn
    have hpow : t≤g^2 := by
      rw [ht,hgp]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact QuarticPureThree.scale_must_be_smaller t g d htR (by exact_mod_cast hpow) hdlR hd2R
  by_cases heq : e=h+1
  · have htone : t=3*g^2 := by
      calc
        t = 3^e := ht
        _ = 3^(h+1) := by rw [heq]
        _ = 3^h*3 := by rw [pow_succ]
        _ = 3*g^2 := by rw [← hgp]; ring
    have hdz : (d : ℤ)=2*(g : ℤ)^2-1 ∨ (d : ℤ)=2*(g : ℤ)^2+1 := by
      rcases hdu with hn | hp
      · left
        have hz : (d : ℤ)+1=2*(g : ℤ)^2 := by exact_mod_cast hn
        linarith
      · right
        exact_mod_cast hp
    have hdivZ : (d : ℤ) ∣ 2*(3*(g : ℤ)^2)^2-1 := by
      have hz : (d : ℤ)*(q : ℤ)+1=2*(t : ℤ)^2 := by exact_mod_cast hprodplus
      have htZ : (t : ℤ)=3*(g : ℤ)^2 := by exact_mod_cast htone
      rw [htZ] at hz
      exact ⟨q,by linarith⟩
    exact QuarticPureThree.gap_one_impossible g d (by exact_mod_cast hg3) hdz hdivZ
  · have hlarge : 9*g^2≤t := by
      calc
        9*g^2 = 3^(h+2) := by rw [pow_add,← hgp]; norm_num; ring
        _ ≤ 3^e := Nat.pow_le_pow_right (by decide) (by omega)
        _ = t := ht.symm
    exact QuarticPureThree.large_branch_impossible t g d q x y hgR
      (by exact_mod_cast hlarge) hdlR hduR' hqdR hprodR hxR hyR
      (by positivity) (by positivity) hlowerR

lemma factor_pair_roots (t d q : ℕ) (ht : 3≤t) (hd : 0<d) (hq : 0<q)
    (hprod : d*q=2*t^2-1)
    (P : ∀ a b : ℕ, 0<a → 0<b →
      a*b=(2*t^2-1)*(2*t^2+1) → IsSquare (a+b)) :
    ∃ x y : ℕ, 0<x ∧ 0<y ∧ Even x ∧ Even y ∧
      x^2=d+(2*t^2+1)*q ∧ y^2=q+(2*t^2+1)*d := by
  have hxprod : d*((2*t^2+1)*q)=(2*t^2-1)*(2*t^2+1) := by
    calc
      _ = (d*q)*(2*t^2+1) := by ring
      _ = _ := by rw [hprod]
  have hyprod : q*((2*t^2+1)*d)=(2*t^2-1)*(2*t^2+1) := by
    calc
      _ = (d*q)*(2*t^2+1) := by ring
      _ = _ := by rw [hprod]
  obtain ⟨x,hx⟩ := P d ((2*t^2+1)*q) hd (by positivity) hxprod
  obtain ⟨y,hy⟩ := P q ((2*t^2+1)*d) hq (by positivity) hyprod
  have hx' : x^2=d+(2*t^2+1)*q := by nlinarith only [hx]
  have hy' : y^2=q+(2*t^2+1)*d := by nlinarith only [hy]
  have hxpos : 0<x := by
    by_contra hn
    have : x=0 := by omega
    rw [this] at hx'
    simp only [zero_pow (by decide : 2≠0)] at hx'
    omega
  have hypos : 0<y := by
    by_contra hn
    have : y=0 := by omega
    rw [this] at hy'
    simp only [zero_pow (by decide : 2≠0)] at hy'
    omega
  have hbase : 1≤2*t^2 := by nlinarith
  have hodd : (d*q)%2=1 := by rw [hprod]; omega
  have hdm : d%2=1 := by
    by_contra hn
    have he : d%2=0 := by omega
    simp [Nat.mul_mod,he] at hodd
  have hqm : q%2=1 := by
    by_contra hn
    have he : q%2=0 := by omega
    simp [Nat.mul_mod,he] at hodd
  have hxe : 2 ∣ x^2 := Nat.dvd_of_mod_eq_zero (by
    rw [hx']; simp [Nat.add_mod,Nat.mul_mod,hdm,hqm])
  have hye : 2 ∣ y^2 := Nat.dvd_of_mod_eq_zero (by
    rw [hy']; simp [Nat.add_mod,Nat.mul_mod,hdm,hqm])
  exact ⟨x,y,hxpos,hypos,
    even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow hxe),
    even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow hye),hx',hy'⟩

lemma composite_lower_data (e : ℕ) (he : 0<e)
    (P : ∀ a b : ℕ, 0<a → 0<b →
      a*b=(2*(3^e)^2-1)*(2*(3^e)^2+1) → IsSquare (a+b))
    (hn : ¬ (2*(3^e)^2-1).Prime) :
    ∃ d q x y : ℕ, d.Prime ∧ d*q=2*(3^e)^2-1 ∧ d≤q ∧ d^2≤2*(3^e)^2-1 ∧
      0<x ∧ 0<y ∧ Even x ∧ Even y ∧
      x^2=d+(2*(3^e)^2+1)*q ∧ y^2=q+(2*(3^e)^2+1)*d := by
  let A := 2*(3^e)^2-1
  let d := A.minFac
  have ht3 : 3≤3^e := by
    calc
      3 = 3^1 := by norm_num
      _ ≤ 3^e := Nat.pow_le_pow_right (by decide) he
  have hbase : 1≤2*(3^e)^2 := by nlinarith
  have hAplus : A+1=2*(3^e)^2 := by dsimp [A]; omega
  have hA17 : 17≤A := by nlinarith
  have hp : d.Prime := Nat.minFac_prime (by omega : A≠1)
  obtain ⟨q,hq⟩ := Nat.minFac_dvd A
  have hprod : d*q=A := hq.symm
  have hsq := Nat.minFac_sq_le_self (show 0<A by omega) hn
  change d^2≤A at hsq
  have hqd : d≤q := by
    apply (mul_le_mul_iff_right₀ hp.pos).mp
    nlinarith only [hsq,hprod]
  obtain ⟨x,y,hx0,hy0,hxe,hye,hx,hy⟩ := factor_pair_roots (3^e) d q ht3 hp.pos
    (by have := hp.pos; omega) hprod P
  exact ⟨d,q,x,y,hp,hprod,hqd,hsq,hx0,hy0,hxe,hye,hx,hy⟩

/-- The lower factor is prime in the entire positive pure-three subcase. -/
theorem lower_prime (e : ℕ) (he : 0<e)
    (P : ∀ a b : ℕ, 0<a → 0<b →
      a*b=(2*(3^e)^2-1)*(2*(3^e)^2+1) → IsSquare (a+b)) :
    (2*(3^e)^2-1).Prime := by
  by_contra hn
  obtain ⟨d,q,x,y,hp,hprod,hqd,hsq,hx0,hy0,hxe,hye,hx,hy⟩ :=
    composite_lower_data e he P hn
  obtain ⟨h,g,u,hh2,_,hheven,hg,hu,humod,hdu,hlower⟩ :=
    QuarticThreeValuation.three_adic_data e d q x y (by omega) hp hprod hqd
      hx0 hy0 hxe hye hx hy
  have ht3 : 3≤3^e := by
    simpa using Nat.pow_le_pow_right (by decide : 0<3) he
  exact arithmetic_contradiction e (3^e) d q x y h g u rfl ht3 hp.pos
    hh2 hheven hg hu humod hdu hsq hqd hprod hx hy hlower

theorem pure_three_primes (e : ℕ) (he : 0<e)
    (P : ∀ a b : ℕ, 0<a → 0<b →
      a*b=(2*(3^e)^2-1)*(2*(3^e)^2+1) → IsSquare (a+b)) :
    (2*(3^e)^2-1).Prime ∧ (2*(3^e)^2+1).Prime :=
  ⟨lower_prime e he P,upper_prime e P⟩

theorem pure_three_iff (e : ℕ) (he : 0<e) :
    (∀ a b : ℕ, 0<a → 0<b →
      a*b=(2*(3^e)^2-1)*(2*(3^e)^2+1) → IsSquare (a+b)) ↔
      (2*(3^e)^2-1).Prime ∧ (2*(3^e)^2+1).Prime := by
  constructor
  · exact pure_three_primes e he
  · intro h
    exact pair_squares_of_primes (3^e) (by positivity) h.1 h.2

/-- The same equivalence for the original fourth-power form of n. -/
theorem pure_three_fourth_power_iff (e : ℕ) (he : 0<e) :
    (∀ a b : ℕ, 0<a → 0<b →
      a*b=4*(3^e)^4-1 → IsSquare (a+b)) ↔
      (2*(3^e)^2-1).Prime ∧ (2*(3^e)^2+1).Prime := by
  rw [← normalized_product (3^e)]
  exact pure_three_iff e he

end QuarticPureThreeComplete
