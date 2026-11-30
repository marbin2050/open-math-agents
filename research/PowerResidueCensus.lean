import FormalConjectures.OEIS.«212844»

/-! Exact finite progress beyond the merged table through 300.
Every odd target from 301 through 399 is certified except the explicitly
listed residuals. These exclusions do not assert nonexistence. The modular
checker follows the repeated-squaring proof in Marcus Buffett's merged R1.
Witness discovery used independent bounded searches; no minimality is claimed. -/
namespace PowerResidueCensus

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem finite_odd_support (k : ℕ) (ho : Odd k) (hlo : 301 ≤ k) (hhi : k ≤ 399)
    (hnot : k ∉ [301, 313, 339, 363]) : ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = k := by
  let f : ℕ → ℕ → ℕ → ℕ := Nat.rec (fun n _ => 1 % n) (fun _ prev n e =>
    if e = 0 then 1 % n else
      let t := prev n (e/2)
      t*t*(if e%2=1 then 2 else 1) % n)
  have sound (l n e : ℕ) (hl : e < 2^l) : f l n e ≡ 2^e [MOD n] := by
    induction l generalizing e with
    | zero =>
      obtain rfl : e = 0 := by simpa using hl
      change 1%n ≡ 2^0 [MOD n]
      simpa only [pow_zero] using (Nat.mod_modEq 1 n)
    | succ l ih =>
      by_cases he : e = 0
      · subst e; simp [f,Nat.mod_modEq]
      · have hh : e/2 < 2^l := by rw [pow_succ] at hl; omega
        have hr := ih (e/2) hh
        change (if e=0 then 1%n else _ % n) ≡ _ [MOD n]
        rw [if_neg he]
        apply (Nat.mod_modEq ..).trans
        change f l n (e/2) * f l n (e/2) * (if e%2=1 then 2 else 1) ≡ 2^e [MOD n]
        by_cases hp : e%2=1
        · have heq : e = (e/2+e/2)+1 := by omega
          conv_rhs => rw [heq,pow_succ,pow_add]
          rw [if_pos hp]
          exact (hr.mul hr).mul_right 2
        · have heq : e = e/2+e/2 := by omega
          conv_rhs => rw [heq,pow_add]
          rw [if_neg hp,mul_one]
          exact hr.mul hr
  let ws : List ℕ := [
    0, 1843, 50257, 551, 6711271,
    1737, 0, 13208491, 37677, 1841843,
    287419, 11845, 391, 995, 1719,
    3293, 2665, 156687119, 1855, 0,
    18871, 660745, 1169, 441, 4301,
    4543, 8625, 3043, 14167, 1479,
    2135124328050410427293395682167, 0, 28699, 1195, 44677292179,
    897, 545737, 377, 415, 2249279,
    82161503, 765, 2773, 2849, 195447,
    1217904713575175336051193901799763675090163, 2065, 1243, 14975, 409979]
  have checked : ∀ i : Fin 50, 301+2*i.val ∉ [301, 313, 339, 363] →
      let n := ws[i.val]!
      1 ≤ n ∧ 301+2*i.val < n ∧ n+2 < 2^141 ∧ f 141 n (n+2) = 301+2*i.val := by
    decide +kernel
  let i : Fin 50 := ⟨(k-301)/2, by omega⟩
  have hik : 301+2*i.val = k := by
    obtain ⟨j,hj⟩ := ho
    dsimp [i]
    omega
  obtain ⟨hn,hkn,hbound,hr⟩ := checked i (by simpa only [hik] using hnot)
  have hs := (sound 141 ws[i.val]! _ hbound).symm
  rw [hr,hik] at hs
  exact ⟨_,hn,Nat.mod_eq_of_modEq hs (by simpa only [hik] using hkn)⟩

theorem odd_365_through_399 (k : ℕ) (ho : Odd k) (hlo : 365 ≤ k) (hhi : k ≤ 399) :
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = k := by
  apply finite_odd_support k ho (by omega) hhi
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  omega

end PowerResidueCensus
