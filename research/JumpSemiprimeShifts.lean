import Mathlib

/-!
General positive-shift classification for two ordered squarefree semiprime
endpoints. Choudhury--Wei, arXiv:2606.10331v4, Theorem 2.2, treats h=12.
The upstream A056777 R1 reduction already proves the excess-one and
excess-two classifications used to pass from one semiprime endpoint.
This file proves the arbitrary-h factorized-endpoint bridge independently.
-/

namespace JumpSemiprimeShifts

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

private theorem pair_formulas {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    (p*q).totient+p+q=p*q+1 ∧ σ 1 (p*q)=p*q+p+q+1 := by
  have hc := (Nat.coprime_primes hp hq).mpr hne
  constructor
  · rw [Nat.totient_mul hc,Nat.totient_prime hp,Nat.totient_prime hq]
    zify [hp.one_le,hq.one_le]
    ring
  · rw [isMultiplicative_sigma.map_mul_of_coprime hc,
      show σ 1 p=p+1 by simpa using sigma_one_apply_prime_pow (i:=1) hp,
      show σ 1 q=q+1 by simpa using sigma_one_apply_prime_pow (i:=1) hq]
    ring

private theorem smaller_lt (p q r s h : ℤ) (hpq : p<q) (hh : 0<h)
    (hsum : p+q=r+s) (hgap : p*q+h=r*s) : p<r := by
  by_contra! hle
  have hsp : p<s := by omega
  have hn := mul_nonneg (sub_nonneg.mpr hle) (show (0:ℤ) ≤ s-p by omega)
  have he : h+(p-r)*(s-p)=0 := by
    linear_combination hgap-p*hsum
  nlinarith

/-- The totient jump alone classifies the two squarefree semiprime endpoints;
the sigma jump follows automatically. -/
theorem ordered_classification {p q r s h : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p<q) (hrs : r<s) (hh : 0<h)
    (hgap : p*q+h=r*s) (hphi : (p*q).totient+h=(r*s).totient) :
    ∃ d b : ℕ, 0<d ∧ d<b ∧ d*b=h ∧ r=p+d ∧ s=p+b ∧
      q=p+d+b ∧ 3≤p ∧ Even d ∧ Even b := by
  have hF := (pair_formulas hp hq hpq.ne).1
  have hG := (pair_formulas hr hs hrs.ne).1
  have hsum : p+q=r+s := by omega
  have hpr : p<r := by
    exact_mod_cast smaller_lt p q r s h (by exact_mod_cast hpq)
      (by exact_mod_cast hh) (by exact_mod_cast hsum) (by exact_mod_cast hgap)
  have hptwo := hp.two_le
  have hp2 : p≠2 := by
    intro he
    have hqo := hq.eq_two_or_odd'.resolve_left (by omega)
    have hro := hr.eq_two_or_odd'.resolve_left (by omega)
    have hso := hs.eq_two_or_odd'.resolve_left (by omega)
    have := Nat.odd_iff.mp hqo
    have := Nat.odd_iff.mp hro
    have := Nat.odd_iff.mp hso
    omega
  have hpo := hp.eq_two_or_odd'.resolve_left hp2
  have hro := hr.eq_two_or_odd'.resolve_left (by omega)
  have hso := hs.eq_two_or_odd'.resolve_left (by omega)
  let d := r-p
  let b := s-p
  have hd : 0<d := by dsimp [d]; omega
  have hdb : d<b := by dsimp [d,b]; omega
  have hR : r=p+d := by dsimp [d]; omega
  have hS : s=p+b := by dsimp [b]; omega
  have hQ : q=p+d+b := by omega
  have hprod : d*b=h := by rw [hR,hS,hQ] at hgap; nlinarith [hgap]
  have hde : Even d := Nat.even_iff.mpr (by
    have := Nat.odd_iff.mp hpo
    have := Nat.odd_iff.mp hro
    omega)
  have hbe : Even b := Nat.even_iff.mpr (by
    have := Nat.odd_iff.mp hpo
    have := Nat.odd_iff.mp hso
    omega)
  exact ⟨d,b,hd,hdb,hprod,hR,hS,hQ,by have := hp.two_le; omega,hde,hbe⟩

/-- Every prime quartet of the stated rectangular shape gives both jumps. -/
theorem quartet_jumps {p d b h : ℕ}
    (hp : p.Prime) (hr : (p+d).Prime) (hs : (p+b).Prime)
    (hq : (p+d+b).Prime) (hd : 0<d) (hdb : d<b) (hh : d*b=h) :
    p*(p+d+b)+h=(p+d)*(p+b) ∧
      (p*(p+d+b)).totient+h=((p+d)*(p+b)).totient ∧
      σ 1 (p*(p+d+b))+h=σ 1 ((p+d)*(p+b)) := by
  have hg : p*(p+d+b)+h=(p+d)*(p+b) := by rw [←hh]; ring
  have hsum : p+(p+d+b)=(p+d)+(p+b) := by ring
  have hF := pair_formulas hp hq (by omega)
  have hG := pair_formulas hr hs (by omega)
  exact ⟨hg,by omega,by omega⟩

theorem classification_iff {p q r s h : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p<q) (hrs : r<s) (hh : 0<h) :
    (p*q+h=r*s ∧ (p*q).totient+h=(r*s).totient ∧
      σ 1 (p*q)+h=σ 1 (r*s)) ↔
    ∃ d b : ℕ, 0<d ∧ d<b ∧ d*b=h ∧ r=p+d ∧ s=p+b ∧
      q=p+d+b ∧ 3≤p ∧ Even d ∧ Even b := by
  constructor
  · rintro ⟨hg,hf,_⟩
    exact ordered_classification hp hq hr hs hpq hrs hh hg hf
  · rintro ⟨d,b,hd,hdb,hprod,rfl,rfl,rfl,_,_,_⟩
    exact quartet_jumps hp hr hs hq hd hdb hprod

private theorem prime_mod_three {p : ℕ} (hp : p.Prime) (h : 3<p) : p%3≠0 := by
  intro he
  have hd := Nat.dvd_iff_mod_eq_zero.mpr he
  rcases (Nat.dvd_prime hp).mp hd with hh|hh <;> omega

/-- The only possible least prime in a non-admissible rectangular quartet is 3. -/
theorem mod_three {p d b : ℕ}
    (hp : p.Prime) (hr : (p+d).Prime) (hs : (p+b).Prime)
    (hq : (p+d+b).Prime) (hp3 : 3<p) (hd : 0<d) (hdb : d<b) :
    3∣d ∨ 3∣b := by
  have h1 := prime_mod_three hp hp3
  have h2 := prime_mod_three hr (by omega)
  have h3 := prime_mod_three hs (by omega)
  have h4 := prime_mod_three hq (by omega)
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
  omega

/-- Except for least prime 3, every such jump is a multiple of twelve. -/
theorem shift_divisibility {p q r s h : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p<q) (hrs : r<s) (hh : 0<h)
    (hgap : p*q+h=r*s) (hphi : (p*q).totient+h=(r*s).totient) :
    4∣h ∧ (p=3 ∨ 12∣h) := by
  obtain ⟨d,b,hd,hdb,hprod,hR,hS,hQ,hp3,hde,hbe⟩ :=
    ordered_classification hp hq hr hs hpq hrs hh hgap hphi
  have h4 : 4∣h := by
    obtain ⟨u,hu⟩ := hde
    obtain ⟨v,hv⟩ := hbe
    refine ⟨u*v,?_⟩
    rw [←hprod,hu,hv]
    ring
  refine ⟨h4,?_⟩
  by_cases he : p=3
  · exact Or.inl he
  right
  have hsplit := mod_three hp (hR ▸ hr) (hS ▸ hs) (hQ ▸ hq) (by omega) hd hdb
  have h3 : 3∣h := by
    rw [←hprod]
    rcases hsplit with hd|hb
    · exact dvd_mul_of_dvd_left hd b
    · exact dvd_mul_of_dvd_right hb d
  apply Nat.dvd_iff_mod_eq_zero.mpr
  have := Nat.dvd_iff_mod_eq_zero.mp h4
  have := Nat.dvd_iff_mod_eq_zero.mp h3
  omega

end JumpSemiprimeShifts
