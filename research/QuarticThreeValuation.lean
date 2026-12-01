import Mathlib

/-!
Elementary 3-adic input for the pure-three branch of A235334.
The arithmetic argument is by @marbin2050, formalized with Codex assistance.
Only Mathlib is imported; no conjectural statement is used.
-/

namespace QuarticThreeValuation

private instance three_prime : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem three_power_extract (n : ℕ) (hn : 0 < n) :
    ∃ u : ℕ, 0 < u ∧ n = 3^(padicValNat 3 n)*u ∧ ¬ 3 ∣ u := by
  obtain ⟨u, hu⟩ := (pow_padicValNat_dvd : 3^(padicValNat 3 n) ∣ n)
  have hp : 0 < 3^(padicValNat 3 n) := by positivity
  have hu0 : 0 < u := by nlinarith
  refine ⟨u, hu0, hu, ?_⟩
  rintro ⟨v, hv⟩
  apply pow_succ_padicValNat_not_dvd (p := 3) (by omega : n ≠ 0)
  refine ⟨v, ?_⟩
  calc
    n = 3^(padicValNat 3 n)*u := hu
    _ = 3^(padicValNat 3 n+1)*v := by rw [hv, pow_succ]; ring

theorem valuation_add_high (a b h : ℕ) (ha0 : 0 < a) (ha : padicValNat 3 a = h)
    (hb : 3^(h+1) ∣ b) : padicValNat 3 (a+b) = h := by
  have hsum : a+b ≠ 0 := by omega
  have hapow : 3^h ∣ a := by rw [← ha]; exact pow_padicValNat_dvd
  have hbp : 3^h ∣ b := (pow_dvd_pow 3 (by omega : h ≤ h+1)).trans hb
  have hlo : h ≤ padicValNat 3 (a+b) :=
    (padicValNat_dvd_iff_le hsum).mp (hapow.add hbp)
  have hnot : ¬ 3^(h+1) ∣ a+b := by
    intro hd
    have had := Nat.dvd_sub hd hb
    simp only [Nat.add_sub_cancel] at had
    apply pow_succ_padicValNat_not_dvd (p := 3) (by omega : a ≠ 0)
    simpa only [ha] using had
  have hhi : padicValNat 3 (a+b) < h+1 := by
    by_contra hh
    exact hnot ((padicValNat_dvd_iff_le hsum).mpr (by omega))
  omega

theorem even_multiple_lower (z E : ℕ) (hz : 0 < z) (he : Even z) (hd : 3^E ∣ z) :
    2*3^E ≤ z := by
  obtain ⟨u, hu⟩ := hd
  have hp : 0 < 3^E := by positivity
  have hu0 : 0 < u := by nlinarith
  have htwo : 2 ∣ 3^E*u := by rw [← hu]; exact even_iff_two_dvd.mp he
  have hnot : ¬ 2 ∣ 3^E := fun h => (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
  have h2u : 2 ∣ u := (Nat.prime_two.dvd_mul.mp htwo).resolve_left hnot
  have hule : 2 ≤ u := Nat.le_of_dvd hu0 h2u
  calc
    2*3^E = 3^E*2 := by ring
    _ ≤ 3^E*u := Nat.mul_le_mul_left _ hule
    _ = z := hu.symm

/-- A factor of x²-y² has enough 3-adic depth to force the required
size bound. No equality of the valuations of x and y is needed. -/
theorem square_difference_bound (e k x y : ℕ) (hk : k < e) (hxy : y < x)
    (hx : Even x) (hy : Even y) (hvx : padicValNat 3 x = k)
    (hdiff : 3^(2*e) ∣ x^2-y^2) : 2*(3^e)^2 ≤ 3^k*(x+y) := by
  have hm0 : x-y ≠ 0 := by omega
  have hp0 : x+y ≠ 0 := by omega
  have hx0 : x ≠ 0 := by omega
  have hfac : (x-y)*(x+y) = x^2-y^2 := by
    simpa only [Nat.mul_comm] using (Nat.sq_sub_sq x y).symm
  have hprod : 2*e ≤ padicValNat 3 (x-y)+padicValNat 3 (x+y) := by
    have hd : 3^(2*e) ∣ (x-y)*(x+y) := hfac ▸ hdiff
    have hv := (padicValNat_dvd_iff_le (mul_ne_zero hm0 hp0)).mp hd
    rwa [padicValNat.mul hm0 hp0] at hv
  have hmin : padicValNat 3 (x-y) ≤ k ∨ padicValNat 3 (x+y) ≤ k := by
    by_contra hh
    have ha : 3^(k+1) ∣ x-y := (padicValNat_dvd_iff_le hm0).mpr (by omega)
    have hb : 3^(k+1) ∣ x+y := (padicValNat_dvd_iff_le hp0).mpr (by omega)
    have ht : 3^(k+1) ∣ 2*x := by
      have h := ha.add hb
      have he : x-y+(x+y) = 2*x := by omega
      rwa [he] at h
    have hv := (padicValNat_dvd_iff_le (mul_ne_zero (by decide : 2 ≠ 0) hx0)).mp ht
    have htwo : padicValNat 3 2 = 0 := by decide +kernel
    rw [padicValNat.mul (by decide : 2 ≠ 0) hx0, htwo, hvx] at hv
    omega
  have hevenm : Even (x-y) := by
    obtain ⟨X,hX⟩ := hx
    obtain ⟨Y,hY⟩ := hy
    exact ⟨X-Y, by omega⟩
  have hbig : 2*3^(2*e-k) ≤ x+y := by
    rcases hmin with hm | hp
    · have hdp : 3^(2*e-k) ∣ x+y := (padicValNat_dvd_iff_le hp0).mpr (by omega)
      exact even_multiple_lower (x+y) (2*e-k) (by omega) (hx.add hy) hdp
    · have hdm : 3^(2*e-k) ∣ x-y := (padicValNat_dvd_iff_le hm0).mpr (by omega)
      have hb := even_multiple_lower (x-y) (2*e-k) (by omega) hevenm hdm
      omega
  have hpow : 3^k*3^(2*e-k) = (3^e)^2 := by
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  calc
    2*(3^e)^2 = 3^k*(2*3^(2*e-k)) := by rw [← hpow]; ring
    _ ≤ 3^k*(x+y) := Nat.mul_le_mul_left _ hbig

private lemma unit_square_mod_three (X : ℕ) (hX : ¬ 3 ∣ X) : X^2 % 3 = 1 := by
  have hlim := Nat.mod_lt X (by decide : 0 < 3)
  have hne : X % 3 ≠ 0 := by intro h; exact hX (Nat.dvd_of_mod_eq_zero h)
  have hcases : X%3=1 ∨ X%3=2 := by omega
  rcases hcases with hm | hm <;> norm_num [Nat.pow_mod, hm]

/-- A local first-coefficient rule, with no factorization of the full n
and no p-adic fields: z is the small d-1 or d+1 factor. -/
theorem first_coefficient (e d x z w : ℕ) (_he : 1 ≤ e)
    (hd0 : 0 < d) (hx0 : 0 < x) (hz0 : 0 < z) (hzsmall : z < (3^e)^2)
    (hz3 : 3 ∣ z)
    (hmods : (d%3=1 ∧ w%3=2) ∨ (d%3=2 ∧ w%3=1))
    (hid : d*x^2 = z*w+4*(3^e)^4) :
    ∃ h k u : ℕ, 2 ≤ h ∧ h < 2*e ∧ h = 2*k ∧ padicValNat 3 x = k ∧
      0 < u ∧ u%3=2 ∧ z=3^h*u := by
  let h := padicValNat 3 z
  let k := padicValNat 3 x
  obtain ⟨u, hu0, hzu, _⟩ := three_power_extract z hz0
  have hpowle : 3^h ≤ z := Nat.le_of_dvd hz0 pow_padicValNat_dvd
  have ht2 : (3^e)^2 = 3^(2*e) := by rw [← pow_mul]; congr 1; omega
  have hh : h < 2*e := by
    have hp : (3 : ℕ)^h < 3^(2*e) := by omega
    exact (pow_lt_pow_iff_right₀ (by decide : 1 < (3 : ℕ))).mp hp
  have hbig : 3^(h+1) ∣ 4*(3^e)^4 := by
    have hp : 3^(h+1) ∣ 3^(4*e) := pow_dvd_pow 3 (by omega)
    apply hp.trans
    refine ⟨4, ?_⟩
    rw [← pow_mul]
    have heq : e*4 = 4*e := by omega
    rw [heq]
    ring
  have hwunit : ¬ 3 ∣ w := by
    intro hd
    have hw := Nat.mod_eq_zero_of_dvd hd
    rcases hmods with hh | hh <;> omega
  have hdunit : ¬ 3 ∣ d := by
    intro hd
    have hw := Nat.mod_eq_zero_of_dvd hd
    rcases hmods with hh | hh <;> omega
  have hw0 : w ≠ 0 := by intro hz; exact hwunit (hz ▸ dvd_zero 3)
  have hwval : padicValNat 3 w = 0 := padicValNat.eq_zero_of_not_dvd hwunit
  have hdval : padicValNat 3 d = 0 := padicValNat.eq_zero_of_not_dvd hdunit
  have ha : padicValNat 3 (z*w) = h := by
    rw [padicValNat.mul (by omega : z ≠ 0) hw0, hwval, add_zero]
  have hsumval := valuation_add_high (z*w) (4*(3^e)^4) h (by positivity) ha hbig
  have h2k : h = 2*k := by
    have hv := congrArg (padicValNat 3) hid
    rw [padicValNat.mul (by omega : d ≠ 0) (pow_ne_zero 2 (by omega : x ≠ 0)),
      padicValNat.pow, hdval, zero_add, hsumval] at hv
    exact hv.symm
  have hh1 : 1 ≤ h := one_le_padicValNat_of_dvd (by omega : z ≠ 0) hz3
  obtain ⟨X, hX0, hX, hXunit⟩ := three_power_extract x hx0
  have hgp : 3^h = (3^k)^2 := by rw [← pow_mul]; congr 1; omega
  have hxSq : x^2 = 3^h*X^2 := by rw [hX, mul_pow, ← hgp]
  obtain ⟨v, hv⟩ := hbig
  have heq : 3^h*(d*X^2) = 3^h*(u*w+3*v) := by
    calc
      3^h*(d*X^2) = d*x^2 := by rw [hxSq]; ring
      _ = z*w+4*(3^e)^4 := hid
      _ = 3^h*(u*w+3*v) := by rw [hzu, hv, pow_succ]; ring
  have hnorm : d*X^2 = u*w+3*v := mul_left_cancel₀ (by positivity : 3^h ≠ 0) heq
  have hXsq := unit_square_mod_three X hXunit
  have hm := congrArg (fun z : ℕ => z % 3) hnorm
  have hl : (d*X^2)%3 = d%3 := by rw [Nat.mul_mod, hXsq]; simp
  have h3v : (3*v)%3 = 0 := Nat.mod_eq_zero_of_dvd ⟨v,rfl⟩
  have hr : (u*w+3*v)%3 = (u*w)%3 := by rw [Nat.add_mod, h3v, add_zero, Nat.mod_mod]
  rw [hl, hr, Nat.mul_mod] at hm
  have hu3 : u%3=2 := by
    rcases hmods with ⟨hdm,hwm⟩ | ⟨hdm,hwm⟩ <;> rw [hdm,hwm] at hm <;> omega
  exact ⟨h,k,u,by omega,hh,h2k,rfl,hu0,hu3,hzu⟩

/-- Actual 3-adic data required by the pure-three lower-factor argument. -/
theorem three_adic_data (e d q x y : ℕ) (he : 1 ≤ e) (hd : d.Prime)
    (hprod : d*q = 2*(3^e)^2-1) (hdq : d ≤ q)
    (hx0 : 0 < x) (_hy0 : 0 < y) (hxEven : Even x) (hyEven : Even y)
    (hx : x^2 = d+(2*(3^e)^2+1)*q)
    (hy : y^2 = q+(2*(3^e)^2+1)*d) :
    ∃ h g u : ℕ, 2 ≤ h ∧ h < 2*e ∧ h%2=0 ∧ g=3^(h/2) ∧
      0 < u ∧ u%3=2 ∧ (d+1=u*g^2 ∨ d=u*g^2+1) ∧
      2*(3^e)^2 ≤ g*(x+y) := by
  let t := 3^e
  change d*q = 2*t^2-1 at hprod
  change x^2 = d+(2*t^2+1)*q at hx
  change y^2 = q+(2*t^2+1)*d at hy
  have ht3 : 3 ≤ t := by
    simpa [t] using Nat.pow_le_pow_right (by decide : 0 < 3) he
  have ht0 : 0 < t := by omega
  have ht9 : 9 ≤ t^2 := by nlinarith
  have hA : 2*t^2-1+1 = 2*t^2 := by omega
  have hd1 := hd.one_lt
  have hdm : d-1+1 = d := by omega
  have hd2 : d^2 ≤ 2*t^2-1 := by
    have h := Nat.mul_le_mul_left d hdq
    nlinarith
  have hsmall : d+1 < t^2 := by
    by_contra hh
    have hle : t^2-1 ≤ d := by omega
    have hp : (t^2-1)^2 ≤ d^2 := Nat.pow_le_pow_left hle 2
    have hsub : t^2-1+1 = t^2 := by omega
    have hsq := congrArg (fun z : ℕ => z^2) hsub
    have hlow := Nat.mul_le_mul_left (t^2) ht9
    nlinarith only [hp, hsq, hlow, hsub, hd2, hA, ht9]
  have htdiv : 3 ∣ t := by
    change 3 ∣ 3^e
    exact dvd_pow_self 3 (by omega : e ≠ 0)
  have htmod : t%3=0 := Nat.mod_eq_zero_of_dvd htdiv
  have ht2mod : (2*t^2)%3=0 := by simp [Nat.mul_mod, Nat.pow_mod, htmod]
  have hplus : d*q+1 = 2*t^2 := by rw [hprod]; exact hA
  have hpmod := congrArg (fun z : ℕ => z%3) hplus
  rw [Nat.add_mod, Nat.mul_mod, ht2mod] at hpmod
  have hmods : (d%3=1 ∧ q%3=2) ∨ (d%3=2 ∧ q%3=1) := by
    have hdl := Nat.mod_lt d (by decide : 0 < 3)
    have hql := Nat.mod_lt q (by decide : 0 < 3)
    interval_cases hD : d%3 <;> interval_cases hQ : q%3
    all_goals norm_num [hD,hQ] at hpmod
    all_goals norm_num [hD,hQ]
  have hAB : (2*t^2-1)*(2*t^2+1)+1 = 4*t^4 := by
    have hb : 2*t^2+1 = (2*t^2-1)+2 := by omega
    calc
      (2*t^2-1)*(2*t^2+1)+1 = (2*t^2-1+1)^2 := by rw [hb]; ring
      _ = 4*t^4 := by rw [hA]; ring
  have hnorm1 : d*x^2+1 = d^2+4*t^4 := by
    calc
      d*x^2+1 = d^2+((2*t^2-1)*(2*t^2+1)+1) := by rw [hx, ← hprod]; ring
      _ = d^2+4*t^4 := by rw [hAB]
  have hfac : (d-1)*(d+1)+1 = d^2 := by
    have hm := congrArg (fun z : ℕ => z*(d+1)) hdm
    nlinarith
  have hnorm : d*x^2 = (d-1)*(d+1)+4*t^4 := by omega
  have hex : ∃ z w : ℕ, 0 < z ∧ z<t^2 ∧ 3 ∣ z ∧
      ((d%3=1 ∧ w%3=2) ∨ (d%3=2 ∧ w%3=1)) ∧
      d*x^2=z*w+4*t^4 ∧ (z=d+1 ∨ z+1=d) := by
    rcases hmods with ⟨hD,_⟩ | ⟨hD,_⟩
    · refine ⟨d-1,d+1,by omega,by omega,?_,Or.inl ⟨hD,by omega⟩,hnorm,Or.inr hdm⟩
      exact Nat.dvd_of_mod_eq_zero (by omega)
    · refine ⟨d+1,d-1,by omega,hsmall,?_,Or.inr ⟨hD,by omega⟩,?_,Or.inl rfl⟩
      · exact Nat.dvd_of_mod_eq_zero (by omega)
      · calc
          d*x^2 = (d-1)*(d+1)+4*t^4 := hnorm
          _ = (d+1)*(d-1)+4*t^4 := by ring
  obtain ⟨z,w,hz0,hzs,hz3,hm,hnorm',hzsign⟩ := hex
  obtain ⟨h,k,u,hh2,hhbound,h2k,hvk,hu0,hu3,hzu⟩ :=
    first_coefficient e d x z w he hd.pos hx0 hz0 hzs hz3 hm hnorm'
  have hqgt : d < q := by
    by_contra hh
    have heq : d=q := by omega
    rcases hmods with hh | hh <;> omega
  have hqd : q-d+d = q := Nat.sub_add_cancel hdq
  have hmul := congrArg (fun z : ℕ => 2*t^2*z) hqd
  have hsquares : x^2 = y^2+2*t^2*(q-d) := by nlinarith only [hx,hy,hmul]
  have hsub0 : 0 < q-d := by omega
  have hdiffpos : 0 < 2*t^2*(q-d) := by positivity
  have hxy : y < x := by
    by_contra hn
    have hle : x ≤ y := by omega
    have hsqle := Nat.pow_le_pow_left hle 2
    omega
  have ht2 : t^2 = 3^(2*e) := by dsimp [t]; rw [← pow_mul]; congr 1; omega
  have hdiff : 3^(2*e) ∣ x^2-y^2 := by
    refine ⟨2*(q-d), ?_⟩
    have hid : x^2-y^2 = 2*t^2*(q-d) := by omega
    rw [hid, ht2]
    ring
  have hlow := square_difference_bound e k x y (by omega) hxy hxEven hyEven hvk hdiff
  have hhalf : h/2=k := by omega
  have hg2 : (3^k)^2 = 3^h := by rw [← pow_mul]; congr 1; omega
  have hcoef : z=u*(3^k)^2 := by rw [hg2, hzu]; ring
  have hdform : d+1=u*(3^k)^2 ∨ d=u*(3^k)^2+1 := by
    rcases hzsign with hz | hz
    · exact Or.inl (hz.symm.trans hcoef)
    · exact Or.inr (by omega)
  exact ⟨h,3^k,u,hh2,hhbound,by omega,by rw [hhalf],hu0,hu3,hdform,hlow⟩

end QuarticThreeValuation
