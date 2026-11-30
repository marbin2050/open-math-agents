import Mathlib

/-!
# The dyadic ray of odd part 27 in OEIS A212844

Source problem: https://oeis.org/A212844. This file proves all targets 27*2^v.
The modular monoid certificate framework is adapted from @William7743,
PR144534, commit c6a68198f0d273d99c69dc4786232beacd7965c0,
`reductions/OeisA212844.conjecture.R1.H2.R1.H2.R2.lean`.
The new certificate proves that 2^e-27 has a prime factor exceeding 27 for e>=6.
The prime-part CRT helper and initial witnesses are adapted from @marcusbuffett,
the upstream root reduction (PR3670). No native_decide is used.
-/

namespace PowerResidueTheoryTwentySeven

private theorem fold {a m k : ℕ} (hk : a^k ≡ 1 [MOD m]) (e : ℕ) :
    a^e ≡ a^(e%k) [MOD m] := by
  conv_lhs => rw [← Nat.mod_add_div e k, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (hk.pow (e/k)).mul_left (a^(e%k))

private structure Row where
  q : ℕ
  t : ℕ
  ps : List ℕ
  mask : ℕ

private def rows : List Row := [
  ⟨17, 64, [5], 23562723457288777237933274347887327596587653695558636457743958594142037852231298354366781743674615449716627209985978922286485617750955934666818384180772094370921875016921938561785582834247745620570120482165250979774093022555211823748080486160597551273286378794073751566702088864273799449919536280093048994076295202⟩,
  ⟨193, 8, [11,13,23], 310101832900241648230720919482796129707517659317914123526247334189463332036651547750309636796274370113117133379971790367862629416979667777130015427918272610589288829933203537488438605658874321992436293064338663654390314510815599710683413290616648791271336531240509704763406258166187978669288959197227991729759985016375638763107394113750161932349311429980971587016059800401115034139591197865769747218732660017034782553866856245659294259920667832537919037701091240450⟩,
  ⟨7, 8, [5,19,23], 35734304629290⟩,
  ⟨89, 8, [5,19,23], 13150382599658066972066236441740743268565552655348227122174845169331806613834466059168268281623880904294894457849882314400505886188818249151246001222136938685456427748083815191872372476096919346426663998367367850⟩,
  ⟨7, 8, [11,23], 11268482935065090⟩,
]

private def closed (s : Row) : Bool :=
  let m := s.q*s.t
  s.mask.testBit (1%m) &&
    (List.range m).all fun i =>
      !s.mask.testBit i || s.ps.all fun p => s.mask.testBit ((p*i)%m)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
private theorem valid : rows.all (fun s =>
    decide (Nat.Coprime s.q s.t ∧ s.t ∣ 64 ∧ (2:ℕ)^15840 ≡ 1 [MOD s.q] ∧ 0 < s.q*s.t)
      && closed s) = true := by decide +kernel

private theorem productMember {s : Row} (hclosed : closed s = true)
    (hm : 0 < s.q*s.t) {l : List ℕ} (hl : ∀ p ∈ l, p ∈ s.ps) :
    s.mask.testBit (l.prod % (s.q*s.t)) = true := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true] at hclosed
  induction l with
  | nil => exact hclosed.1
  | cons p l ih =>
    have hi := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    have hc := hclosed.2 (l.prod % (s.q*s.t))
        (List.mem_range.mpr (Nat.mod_lt _ hm))
    simp [hi] at hc
    have hp := hc p (hl p (by simp))
    simpa only [List.prod_cons, Nat.mul_mod_mod] using hp

private def primes : List ℕ := [3,5,7,11,13,17,19,23]

private def rowCheck (h r : ℕ) (s : Row) : Bool :=
  primes.all (fun p => (64*2^r)%p != h%p || s.ps.contains p) &&
    !s.mask.testBit ((64*2^r+h*(s.q*s.t)-h) % (s.q*s.t))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
private theorem covers : (List.range 15840).all (fun r => rows.any (rowCheck 27 r)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem primePeriod : primes.all (fun p =>
    decide ((2:ℕ)^15840 ≡ 1 [MOD p])) = true := by decide +kernel

private theorem smallFactors {h e : ℕ} (hh : h=27) (he : 6 ≤ e)
    (hlarge : h < 2^e) {p : ℕ} (hp : p.Prime) (hd : p ∣ 2^e-h) (hp21 : p ≤ 27) :
    p ∈ primes := by
  have hp2 := hp.two_le
  have hres : 2^e ≡ h [MOD p] :=
    ((Nat.modEq_iff_dvd' hlarge.le).mpr hd).symm
  have hnot2 : p ≠ 2 := by
    intro hp2
    subst p
    have hz : 2^e ≡ 0 [MOD 2] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 2 (by omega))
    have H := hres.symm.trans hz
    subst h; contradiction
  interval_cases p <;> norm_num [primes] at *

private theorem hex (e : ℕ) (he : 6 ≤ e) : 2^e = 64*2^(e-6) := by
  nth_rw 1 [show e = 6+(e-6) by omega]
  rw [pow_add]
  rfl

private theorem reduce {e p : ℕ} (he : 6 ≤ e) (hp : (2:ℕ)^15840 ≡ 1 [MOD p]) :
    2^e ≡ 64*2^((e-6)%15840) [MOD p] := by
  rw [hex e he]
  exact (fold hp (e-6)).mul_left 64

private theorem rowExcludes {h e : ℕ} (hh : h=27) (he : 6 ≤ e)
    (hlarge : h < 2^e) (hsmooth : ∀ p : ℕ, p.Prime → p ∣ 2^e-h → p ≤ 27)
    {s : Row} (hvalid : Nat.Coprime s.q s.t ∧ s.t ∣ 64 ∧
      (2:ℕ)^15840 ≡ 1 [MOD s.q] ∧ 0 < s.q*s.t)
    (hsclosed : closed s = true) (hscheck : rowCheck h ((e-6)%15840) s = true) : False := by
  let N := 2^e-h
  let r := (e-6)%15840
  have hsum : N+h = 2^e := Nat.sub_add_cancel hlarge.le
  obtain ⟨hc, ht, hq, hm⟩ := hvalid
  have allFactors (p : ℕ) (hp : p.Prime) (hd : p ∣ N) : p ∈ s.ps := by
    have hpm := smallFactors hh he hlarge hp hd (hsmooth p hp hd)
    have hres : 2^e ≡ h [MOD p] :=
      ((Nat.modEq_iff_dvd' hlarge.le).mpr hd).symm
    have hper : (2:ℕ)^15840 ≡ 1 [MOD p] :=
      of_decide_eq_true (List.all_eq_true.mp primePeriod p hpm)
    have heq : (64*2^r)%p = h%p := (reduce he hper).symm.trans hres
    simp only [rowCheck, Bool.and_eq_true, List.all_eq_true] at hscheck
    simpa [show (64*2^((e-6)%15840))%p = h%p from heq] using hscheck.1 p hpm
  have hprod := productMember hsclosed hm
    (l := N.primeFactorsList) (fun p hp => allFactors p
      (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList (Nat.sub_pos_of_lt hlarge).ne'] at hprod
  have h64 {a : ℕ} : 64*2^a ≡ 0 [MOD s.t] :=
    Nat.modEq_zero_iff_dvd.mpr (ht.trans (dvd_mul_right _ _))
  have hred : 2^e ≡ 64*2^r [MOD s.q*s.t] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨reduce he hq, by rw [hex e he]; exact h64.trans h64.symm⟩
  let X := 64*2^r + h*(s.q*s.t) - h
  have hx : X+h = 64*2^r + h*(s.q*s.t) := by
    have := Nat.mul_le_mul_left h (show 1 ≤ s.q*s.t by omega)
    simp only [Nat.mul_one] at this
    dsimp [X]
    omega
  have hn : N ≡ X [MOD s.q*s.t] := by
    apply Nat.ModEq.add_right_cancel' h
    rw [hsum, hx]
    exact hred.trans (by simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod])
  rw [show N % (s.q*s.t) = X % (s.q*s.t) from hn] at hprod
  simp [rowCheck, ← show r = (e-6)%15840 from rfl, X, hprod] at hscheck

theorem large_prime_factor (e : ℕ) (he : 6 ≤ e) :
    ∃ p : ℕ, p.Prime ∧ 27 < p ∧ p ∣ 2^e-27 := by
  have hlarge : 27 < 2^e := lt_of_lt_of_le (by decide : 27 < 2^6)
    (Nat.pow_le_pow_right (by decide) he)
  by_contra! hnone
  have hrows := List.all_eq_true.mp covers ((e-6)%15840)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  obtain ⟨s, hs, hscheck⟩ := List.any_eq_true.mp hrows
  have hv := List.all_eq_true.mp valid s hs
  simp only [Bool.and_eq_true] at hv
  exact rowExcludes rfl he hlarge
    (fun p hp hd => le_of_not_gt (fun h => hnone p hp h hd))
    (of_decide_eq_true hv.1) hv.2 hscheck


private theorem fermat_exponent (C p : ℕ) (hp : p.Prime) :
    2^(C*p+2) ≡ 2^(C+2) [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  rw [pow_add, pow_add, Nat.mul_comm C p, pow_mul, ZMod.pow_card]

private theorem prime_part (v h p : ℕ) (hp : p.Prime) (ho : Odd p) (hh : h < p)
    (hres : 2^(2^v+2-v) ≡ h [MOD p]) : 2^(2^v*p+2) % (2^v*p) = 2^v*h := by
  have hv := v.lt_two_pow_self
  have hC : 0 < 2^v := by positivity
  apply Nat.mod_eq_of_modEq _ (Nat.mul_lt_mul_of_pos_left hh hC)
  apply (Nat.modEq_and_modEq_iff_modEq_mul (ho.coprime_two_left.pow_left v)).mp
  refine ⟨?_,(fermat_exponent (2^v) p hp).trans ?_⟩
  · have := Nat.le_mul_of_pos_right (2^v) hp.pos
    have hz : 2^(2^v*p+2) ≡ 0 [MOD 2^v] :=
      Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))
    exact hz.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
  · have he : 2^v+2 = v+(2^v+2-v) := by omega
    rw [he,pow_add]
    exact hres.mul_left _

private theorem modular_witness (n k : ℕ) (hk : k < n)
    (hc : (2 : ZMod n)^(n+2) = k) : 2^(n+2)%n=k := by
  apply Nat.mod_eq_of_modEq _ hk
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hc

/-- Every nonnegative dyadic multiple of 27 occurs in OEIS A212844. -/
theorem twentyseven_ray (v : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ 2^(n+2)%n=2^v*27 := by
  by_cases hv : v < 3
  · interval_cases v
    · refine ⟨16777,by decide,?_⟩
      apply modular_witness _ _ (by decide)
      reduce_mod_char
    · refine ⟨143,by decide,?_⟩
      apply modular_witness _ _ (by decide)
      reduce_mod_char
    · refine ⟨484,by decide,?_⟩
      apply modular_witness _ _ (by decide)
      reduce_mod_char
  have grow (j : ℕ) (hj : 3 ≤ j) : j+6 ≤ 2^j+2 := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  let T := 2^v+2-v
  have hT : 6 ≤ T := by dsimp [T]; have := grow v (by omega); omega
  obtain ⟨p,hp,hp27,hd⟩ := large_prime_factor T hT
  have hpow : 27 < 2^T := lt_of_lt_of_le (by decide : 27 < 2^6)
    (Nat.pow_le_pow_right (by decide) hT)
  have hres : 2^T ≡ 27 [MOD p] := ((Nat.modEq_iff_dvd' hpow.le).mpr hd).symm
  exact ⟨2^v*p,Nat.mul_pos (by positivity) hp.pos,
    prime_part v 27 p hp (hp.odd_of_ne_two (by omega)) hp27 hres⟩

end PowerResidueTheoryTwentySeven
