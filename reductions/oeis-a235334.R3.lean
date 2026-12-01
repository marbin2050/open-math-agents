import OMAStatements.S_oeis_a235334

/-!
Reduction R3 of A235334. The residual statements concern the lower factor
and the upper factor when the parameter has a prime divisor congruent to 1
modulo 4. Normalization is reused from the merged R2 by @marbin2050,
commit 57b0f3ec80f674b6349472df32daea7b7a9da7a9.

Upper-factor restrictions use the sums-of-two-squares argument by
@marbin2050, formalized with Codex assistance. The inert-prime norm descent
and its consequences are included below; no conjectural helper is imported.
-/

namespace OMA.R_oeis_a235334_R3

/-- Primality of the lower factor for every normalized parameter. -/
def H1 : Prop := ∀ t : ℕ, 2 ≤ t →
  (∀ a b : ℕ, 0 < a → 0 < b →
    a*b = (2*t^2-1)*(2*t^2+1) → IsSquare (a+b)) →
  (2*t^2-1).Prime

/-- The upper factor in the remaining parameter class, which has a prime
divisor congruent to 1 modulo 4. -/
def H2 : Prop := ∀ t : ℕ, 2 ≤ t →
  (∃ p : ℕ, p.Prime ∧ p ∣ t ∧ p % 4 = 1) →
  (∀ a b : ℕ, 0 < a → 0 < b →
    a*b = (2*t^2-1)*(2*t^2+1) → IsSquare (a+b)) →
  (2*t^2+1).Prime

lemma even_root {z : ℕ} (h : (z * z) % 2 = 0) : ∃ w, z = 2 * w := by
  have hz : z % 2 = 0 := by
    have hc : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases hc with hc | hc
    · exact hc
    · have : (z * z) % 2 = 1 := by simp [Nat.mul_mod, hc]
      omega
  exact ⟨z / 2, by omega⟩

lemma normalize {n : ℕ} (hn : 3 < n)
    (hP : ∀ a b : ℕ, 0 < a → 0 < b → a * b = n → IsSquare (a + b)) :
    ∃ t : ℕ, 2 ≤ t ∧ n + 1 = 4 * t ^ 4 ∧
      n = (2 * t ^ 2 - 1) * (2 * t ^ 2 + 1) := by
  obtain ⟨s, hs⟩ := hP 1 n (by omega) (by omega) (by omega)
  have hspos : 2 ≤ s := by nlinarith
  have hsm : s - 1 + 1 = s := by omega
  have hfac : (s - 1) * (s + 1) = n := by nlinarith
  obtain ⟨z, hz⟩ := hP (s - 1) (s + 1) (by omega) (by omega) hfac
  have hzs : z * z = 2 * s := by omega
  obtain ⟨t, hzt⟩ := even_root (by omega : (z * z) % 2 = 0)
  have hst : s = 2 * t ^ 2 := by nlinarith [hzt]
  have ht : 2 ≤ t := by
    by_contra hc
    have : t = 0 ∨ t = 1 := by omega
    rcases this with ht | ht <;> subst t <;> norm_num at hst <;> nlinarith
  have htbase : 1 ≤ 2 * t ^ 2 := by nlinarith
  have hsub : 2 * t ^ 2 - 1 + 1 = 2 * t ^ 2 := by omega
  refine ⟨t, ht, ?_, ?_⟩ <;> nlinarith [sq_nonneg (t ^ 2)]

private lemma square_mod_four (x : ℕ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  have h := Nat.mod_lt x (by decide : 0 < 4)
  interval_cases hx : x % 4 <;> norm_num [Nat.pow_mod, hx]

lemma two_dvd_of_four_dvd_sum {x y : ℕ} (h : 4 ∣ x^2+y^2) :
    2 ∣ x ∧ 2 ∣ y := by
  have hx := square_mod_four x
  have hy := square_mod_four y
  have hs : (x^2 % 4+y^2 % 4) % 4 = 0 := by
    have he := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod] at he
    exact he
  have hx0 : x^2 % 4 = 0 := by omega
  have hy0 : y^2 % 4 = 0 := by omega
  exact ⟨Nat.prime_two.dvd_of_dvd_pow
      ((by decide : 2 ∣ 4).trans (Nat.dvd_of_mod_eq_zero hx0)),
    Nat.prime_two.dvd_of_dvd_pow
      ((by decide : 2 ∣ 4).trans (Nat.dvd_of_mod_eq_zero hy0))⟩

lemma prime_dvd_of_square_dvd_sum (p x y : ℕ) (hp : p.Prime) (hp4 : p % 4 ≠ 1)
    (hd : p^2 ∣ x^2+y^2) : p ∣ x ∧ p ∣ y := by
  by_cases hp2 : p = 2
  · subst p
    exact two_dvd_of_four_dvd_sum (by simpa using hd)
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr hp2
  have hp3 : p % 4 = 3 := by omega
  let : Fact p.Prime := ⟨hp⟩
  have hd' : p ∣ x^2+y^2 := (show p ∣ p^2 from ⟨p, by ring⟩).trans hd
  have hz : (x : ZMod p)^2+(y : ZMod p)^2 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (x^2+y^2) p).mpr hd'
    simpa only [Nat.cast_add, Nat.cast_pow] using h
  have he : (x : ZMod p)^2 = -(y : ZMod p)^2 := by linear_combination hz
  constructor
  · by_contra hn
    have hx : (x : ZMod p) ≠ 0 := by
      intro hz0
      exact hn ((ZMod.natCast_eq_zero_iff x p).mp hz0)
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq hx he) hp3
  · by_contra hn
    have hy : (y : ZMod p) ≠ 0 := by
      intro hz0
      exact hn ((ZMod.natCast_eq_zero_iff y p).mp hz0)
    exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy he) hp3

/-- A square divisor supported on 2 and primes 3 mod 4 divides both
coordinates of a sum of two squares. -/
lemma inert_norm_descent (m x y : ℕ) (hm0 : 0 < m)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ m → p % 4 ≠ 1)
    (hd : m^2 ∣ x^2+y^2) : m ∣ x ∧ m ∣ y := by
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    by_cases hm1 : m = 1
    · simp [hm1]
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
    obtain ⟨k, hk⟩ := hpm
    have hk0 : 0 < k := by nlinarith [hp.pos]
    have hklt : k < m := by nlinarith [hp.two_le]
    have hpdiv : p ∣ m := ⟨k, hk⟩
    have hp2 : p^2 ∣ m^2 := ⟨k^2, by rw [hk]; ring⟩
    obtain ⟨hpx, hpy⟩ := prime_dvd_of_square_dvd_sum p x y hp (hpr p hp hpdiv) (hp2.trans hd)
    obtain ⟨X, hx⟩ := hpx
    obtain ⟨Y, hy⟩ := hpy
    have hdsmall : k^2 ∣ X^2+Y^2 := by
      obtain ⟨z, hz⟩ := hd
      refine ⟨z, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
      calc
        p^2*(X^2+Y^2) = x^2+y^2 := by rw [hx, hy]; ring
        _ = m^2*z := hz
        _ = p^2*(k^2*z) := by rw [hk]; ring
    have hprk : ∀ q : ℕ, q.Prime → q ∣ k → q % 4 ≠ 1 := by
      intro q hq hqk
      apply hpr q hq
      rw [hk]
      exact dvd_mul_of_dvd_right hqk p
    obtain ⟨hkX, hkY⟩ := ih k hklt X Y hk0 hprk hdsmall
    constructor
    · obtain ⟨z, hz⟩ := hkX
      refine ⟨z, ?_⟩
      rw [hx, hk, hz]
      ring
    · obtain ⟨z, hz⟩ := hkY
      refine ⟨z, ?_⟩
      rw [hy, hk, hz]
      ring

/-- Every upper-factor divisor is a root of 1 modulo 4s² for any
divisor s of t supported on 2 and primes congruent to 3 mod 4. -/
lemma upper_divisor_congruence (t s d : ℕ) (ht : 0 < t) (hs : 0 < s) (hst : s ∣ t)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ s → p % 4 ≠ 1)
    (hd : d ∣ 2*t^2+1)
    (P : ∀ a b : ℕ, 0 < a → 0 < b →
      a*b = (2*t^2-1)*(2*t^2+1) → IsSquare (a+b)) :
    d^2 % (2*s)^2 = 1 := by
  let A := 2*t^2-1
  let B := 2*t^2+1
  have hA : A+1 = 2*t^2 := by
    dsimp [A]
    have hpos : 0 < 2*t^2 := by positivity
    omega
  have hApos : 0 < A := by
    have ht2 : 0 < t^2 := by positivity
    omega
  have hBpos : 0 < B := by positivity
  obtain ⟨q, hB⟩ := hd
  change B = d*q at hB
  have hdpos : 0 < d := by nlinarith [hBpos]
  have hqpos : 0 < q := by nlinarith [hBpos]
  obtain ⟨x, hx⟩ := P d (A*q) hdpos (by positivity) (by change d*(A*q)=A*B; rw [hB]; ring)
  obtain ⟨y, hy⟩ := P (A*d) q (by positivity) hqpos (by change (A*d)*q=A*B; rw [hB]; ring)
  have hx2 : x^2 = d+A*q := by simpa [pow_two] using hx.symm
  have hy2 : y^2 = A*d+q := by simpa [pow_two] using hy.symm
  have hodd : Odd (d*q) := by rw [← hB]; exact odd_two_mul_add_one (t^2)
  obtain ⟨hdo, hqo⟩ := Nat.odd_mul.mp hodd
  obtain ⟨z, hz⟩ := hdo.add_odd hqo
  have hsum : (2*t)^2 ∣ x^2+y^2 := by
    refine ⟨z, ?_⟩
    calc
      x^2+y^2 = (A+1)*(d+q) := by rw [hx2, hy2]; ring
      _ = (2*t^2)*(z+z) := by rw [hA, hz]
      _ = (2*t)^2*z := by ring
  have hsupport : ∀ p : ℕ, p.Prime → p ∣ 2*s → p % 4 ≠ 1 := by
    intro p hp hpd
    rcases hp.dvd_mul.mp hpd with hp2 | hps
    · have hpL := Nat.le_of_dvd (by decide : 0 < 2) hp2
      have hpG := hp.two_le
      have he : p = 2 := by omega
      omega
    · exact hpr p hp hps
  obtain ⟨w, htw⟩ := hst
  have hscale : (2*s)^2 ∣ (2*t)^2 := ⟨w^2, by rw [htw]; ring⟩
  have hnorm := inert_norm_descent (2*s) x y (by positivity) hsupport (hscale.trans hsum)
  obtain ⟨X, hX⟩ := hnorm.1
  have hxsq : (2*s)^2 ∣ x^2 := ⟨X^2, by rw [hX]; ring⟩
  have hdx : (2*s)^2 ∣ d*x^2 := dvd_mul_of_dvd_right hxsq d
  have htt : (2*t)^2 ∣ 4*t^4 := ⟨t^2, by ring⟩
  have ht4 : (2*s)^2 ∣ 4*t^4 := hscale.trans htt
  have hBrel : B = A+2 := by dsimp [B]; omega
  have hN : A*B+1 = 4*t^4 := by
    calc
      A*B+1 = (A+1)^2 := by rw [hBrel]; ring
      _ = 4*t^4 := by rw [hA]; ring
  have hid : d*x^2+1 = d^2+4*t^4 := by
    calc
      d*x^2+1 = d^2+(A*B+1) := by rw [hx2, hB]; ring
      _ = d^2+4*t^4 := by rw [hN]
  have hmod := congrArg (fun v : ℕ => v % (2*s)^2) hid
  have hm1 : 1 < (2*s)^2 := by nlinarith
  have hxmod := Nat.mod_eq_zero_of_dvd hdx
  have htmod := Nat.mod_eq_zero_of_dvd ht4
  have hl : (d*x^2+1) % (2*s)^2 = 1 := by
    rw [Nat.add_mod, hxmod, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hm1]
  have hr : (d^2+4*t^4) % (2*s)^2 = d^2 % (2*s)^2 := by
    rw [Nat.add_mod, htmod, add_zero, Nat.mod_mod]
  rw [hl, hr] at hmod
  exact hmod.symm

lemma upper_divisor_gt (t s d : ℕ) (ht : 0 < t) (hs : 0 < s) (hst : s ∣ t)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ s → p % 4 ≠ 1)
    (hd : d ∣ 2*t^2+1) (hd1 : 1 < d)
    (P : ∀ a b : ℕ, 0 < a → 0 < b →
      a*b = (2*t^2-1)*(2*t^2+1) → IsSquare (a+b)) : 2*s < d := by
  have hc := upper_divisor_congruence t s d ht hs hst hpr hd P
  by_contra hn
  have hle : d^2 ≤ (2*s)^2 := by gcongr; omega
  rcases lt_or_eq_of_le hle with hlt | he
  · rw [Nat.mod_eq_of_lt hlt] at hc
    nlinarith
  · rw [he, Nat.mod_self] at hc
    omega

/-- The upper factor is prime whenever t has no prime divisor 1 mod 4. -/
lemma upper_prime (t : ℕ) (ht : 0 < t)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ t → p % 4 ≠ 1)
    (P : ∀ a b : ℕ, 0 < a → 0 < b →
      a*b = (2*t^2-1)*(2*t^2+1) → IsSquare (a+b)) : (2*t^2+1).Prime := by
  by_contra hn
  let p := (2*t^2+1).minFac
  have hp : p.Prime := Nat.minFac_prime (by nlinarith : 2*t^2+1 ≠ 1)
  have hd : p ∣ 2*t^2+1 := Nat.minFac_dvd _
  have hbig := upper_divisor_gt t t p ht ht (dvd_refl t) hpr hd hp.one_lt P
  have hsq := Nat.minFac_sq_le_self (by positivity : 0 < 2*t^2+1) hn
  have hpow : (2*t)^2 < p^2 := Nat.pow_lt_pow_left hbig (by decide : 2 ≠ 0)
  change p^2 ≤ 2*t^2+1 at hsq
  nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235334.main := by
  intro h1 h2 n hn hP
  obtain ⟨t,ht,_,hnfac⟩ := normalize hn hP
  have Pt : ∀ a b : ℕ, 0<a → 0<b →
      a*b=(2*t^2-1)*(2*t^2+1) → IsSquare (a+b) := by
    simpa only [hnfac] using hP
  have hlo := h1 t ht Pt
  have hhi : (2*t^2+1).Prime := by
    by_cases hex : ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ p % 4 = 1
    · exact h2 t ht hex Pt
    · apply upper_prime t (by omega) ?_ Pt
      intro p hp hpt hpmod
      exact hex ⟨p,hp,hpt,hpmod⟩
  have htbase : 1 ≤ 2*t^2 := by nlinarith
  have hnear : 2*t^2-1+2 = 2*t^2+1 := by omega
  constructor
  · refine ⟨2*t^2-1,hlo,?_,?_⟩
    · simpa only [hnear] using hhi
    · simpa only [hnear] using hnfac
  · simpa only [Nat.add_comm] using hP 1 n (by decide) (by omega) (by simp)

end OMA.R_oeis_a235334_R3
