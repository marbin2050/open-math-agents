import HalfFibStructure

/-!
An explicit square-root bound for adjacent unit gaps of the official A120424.
The run/exclusion arguments adapt @jh005479-sudo's A120424Blocks.lean:
https://github.com/jh005479-sudo/open-math-agents/blob/ef4c2d9017eceb665089444ed8d9483320ab6281/research/A120424Blocks.lean
with credit there to
@bepolabs, @KoaOkano, and @Pockenauer-AI. Quantitative growth is imported
from the independently checked HalfFibStructure module.
For N>=2, the late count J obeys J^2+5J+4<=2N. The complete unit-gap
count through N is at most 2+floor(sqrt(2N)). These estimates are compatible
with either finitely or infinitely many unit gaps.
-/
namespace HalfFibGapCount
open OeisA120424 HalfFibLocal

abbrev gap (x y d : Nat) : Prop := x = y+d ∨ y = x+d
abbrev unitGap (i : Nat) : Prop := gap (a i) (a (i+1)) 1
abbrev boundary (i : Nat) : Prop := a i % 4 = 0 ∧ a (i+1) % 2 = 1

theorem even_run (v i d : Nat) (hd : d % 2 = 1) (he : a i % 2 = 0)
    (hmod : (a i + 2 * a (i + 1)) % 4 = 2) (hg : gap (a i) (a (i + 1)) (2 ^ v * d)) :
    boundary (i + v) ∧ gap (a (i + v)) (a (i + v + 1)) d ∧
    ∀ j, i  ≤  j → j  <  i + v → ¬ unitGap j := by
  induction v generalizing i with
  | zero =>
    simp only [Nat.add_zero, Nat.pow_zero, Nat.one_mul] at *
    have ho : a (i + 1) % 2 = 1 := by rcases hg with h|h <;> omega
    exact ⟨⟨by omega, ho⟩, hg, by omega⟩
  | succ v ih =>
    have hg' : gap (a i) (a (i + 1)) (2 * (2 ^ v * d)) := by
      simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hg
    have ey : a (i + 1) % 2 = 0 := by rcases hg' with h|h <;> omega
    have next : a (i + 2) = a (i + 1) / 2 + a i / 2 := by
      change f (a (i + 1)) + f (a i) = _
      simp only [f, ey, he, if_true]
    have inv : (a (i + 1) + 2 * a (i + 2)) % 4 = 2 := by omega
    have nextGap : gap (a (i + 1)) (a (i + 2)) (2 ^ v * d) := by
      rcases hg' with h|h
      · right; omega
      · left; omega
    obtain ⟨b, g, early⟩ := ih (i + 1) ey inv nextGap
    rw [show i + (v + 1) = (i + 1) + v by omega]
    refine ⟨b, g, ?_⟩
    intro j lo hi
    by_cases eq : j = i
    · subst j; intro unit; rcases unit with h|h <;> omega
    · exact early j (by omega) hi

lemma next_boundary_data (i : Nat) (hi : boundary i) :
    ∃ j v d : Nat, i  <  j ∧ j = i+3+v ∧ 0  <  d ∧ d % 2 = 1 ∧
      a i = 4*(2^v*d) ∧ boundary j ∧ (unitGap j ↔ d=1) ∧
      ∀ t, i  <  t → t  <  j → ¬ unitGap t := by
  rcases hi with ⟨mult, odd⟩
  have nonzero : i ≠ 0 := by intro h; subst i; exact (by decide : a 0 % 4 ≠ 0) mult
  have big : 3  ≤  a i := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
    exact (pair_lower s).1
  let u := a i / 4
  let y := a (i + 1)
  have byval : 3  ≤  y := (pair_lower i).1
  have e : a i = 4 * u := by dsimp [u]; omega
  have yodd : y % 2 = 1 := odd
  have raw (j : Nat) : a (j + 2) = f (a (j + 1)) + f (a j) := rfl
  have h2 : a (i + 2) = y + 2 * u := by
    rw [raw]; change f y + f (a i) = _
    unfold f; rw [if_neg (by omega), if_pos (by omega)]; omega
  have h3 : a (i + 3) = 2 * y + 2 * u := by
    rw [raw (i + 1), h2]; change f (y + 2 * u) + f y = _
    unfold f; rw [if_neg (by omega), if_neg (by omega)]; omega
  have h4 : a (i + 4) = 2 * y + 3 * u := by
    rw [raw (i + 2), h3, h2]
    unfold f; rw [if_pos (by omega), if_neg (by omega)]; omega
  have up : 0  <  u := by omega
  obtain ⟨v, d, hdodd, hu⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt up)
  have hd : d % 2 = 1 := Nat.odd_iff.mp hdodd
  have initial : gap (a (i + 3)) (a (i + 4)) (2 ^ v * d) := Or.inr (by omega)
  obtain ⟨bend, gend, before⟩ := even_run v (i + 3) d hd (by omega) (by change (a (i + 3) + 2 * a (i + 4)) % 4 = 2; omega) initial
  refine ⟨i + 3 + v, v, d, by omega, rfl, by omega, hd, by omega, bend, ?_, ?_⟩
  · have unit_iff : unitGap (i + 3 + v) ↔ d=1 := by
      constructor
      · intro h; rcases h with h|h <;> rcases gend with g|g <;> omega
      · rintro rfl; exact gend
    exact unit_iff
  · intro t lo hi
    by_cases near : t  <  i + 3
    · have cases : t=i + 1 ∨ t=i + 2 := by omega
      have hy : a (i + 1) = y := rfl
      rcases cases with rfl|rfl
      · change ¬ gap (a (i + 1)) (a (i + 2)) 1
        rw [hy, h2]; rintro (h|h) <;> omega
      · change ¬ gap (a (i + 2)) (a (i + 3)) 1
        rw [h2, h3]; rintro (h|h) <;> omega
    · exact before t (by omega) hi


lemma odd_factor_unique (v w d e : Nat) (hd : d%2=1) (he : e%2=1)
    (h : 2^v*d = 2^w*e) : v=w := by
  induction v generalizing w with
  | zero =>
    cases w with
    | zero => rfl
    | succ w =>
      rw [pow_succ, Nat.mul_right_comm] at h
      simp only [pow_zero, one_mul] at h
      omega
  | succ v ih =>
    rw [pow_succ, Nat.mul_right_comm] at h
    cases w with
    | zero => simp only [pow_zero, one_mul] at h; omega
    | succ w =>
      rw [pow_succ, Nat.mul_right_comm] at h
      have hc : 2^v*d = 2^w*e := by nlinarith [h]
      exact congrArg Nat.succ (ih w hc)

lemma next_boundary_step (i : Nat) (hi : boundary i) :
    ∃ j v d : Nat, i  <  j ∧ j = i+3+v ∧ 0  <  d ∧ d%2=1 ∧
      a i = 4*(2^v*d) ∧ boundary j ∧ (unitGap j ↔ d=1) ∧
      (∀ t, i < t → t < j → ¬ unitGap t) ∧
      2*a i  <  a j ∧ a j  <  4*a i := by
  obtain ⟨j,v,d,hij,hj,hdp,hd,hform,hbj,hiff,hearly⟩ := next_boundary_data i hi
  obtain ⟨w,e,_,he,hform',_,_,hlo,hhi⟩ := HalfFibLocal.next_terminal_growth i hi.1 hi.2
  have hfactor : 2^v*d = 2^w*e := by omega
  have hvw := odd_factor_unique v w d e hd he hfactor
  have hj' : j = i+3+w := by omega
  rw [← hj'] at hlo hhi
  exact ⟨j,v,d,hij,hj,hdp,hd,hform,hbj,hiff,hearly,hlo,hhi⟩

lemma counter_const (C : Nat → Nat)
    (hstep : ∀ n, C (n+1) = C n + if 2 < n+1 ∧ unitGap (n+1) then 1 else 0)
    (i j : Nat) (hij : i ≤ j)
    (hz : ∀ t, i < t → t ≤ j → ¬ unitGap t) : C j = C i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [hstep j, if_neg (by intro h; exact hz (j+1) (by omega) (by omega) h.2), Nat.add_zero]
    exact ih (fun t ht hj => hz t ht (by omega))

lemma counter_endpoint (C : Nat → Nat)
    (hstep : ∀ n, C (n+1) = C n + if 2 < n+1 ∧ unitGap (n+1) then 1 else 0)
    (i j : Nat) (hi : 2 ≤ i) (hij : i < j)
    (hz : ∀ t, i < t → t < j → ¬ unitGap t) :
    C j = C i + if unitGap j then 1 else 0 := by
  have hc := counter_const C hstep i (j-1) (by omega)
    (fun t ht hj => hz t ht (by omega))
  have hlast := hstep (j-1)
  rw [show j-1+1=j by omega, hc] at hlast
  simpa [show 2 < j by omega] using hlast

set_option maxHeartbeats 800000 in
lemma counter_bound (C : Nat → Nat)
    (hstep : ∀ n, C (n+1) = C n + if 2 < n+1 ∧ unitGap (n+1) then 1 else 0)
    (N i c : Nat) (hi : 2 ≤ i) (hiN : i ≤ N) (hb : boundary i) (hCi : C i=c)
    (hpow : 2^(c+2) ≤ a i) (hindex : c^2+5*c+4 ≤ 2*i) :
    (C N)^2+5*C N+4  ≤  2*N := by
  obtain ⟨j,v,d,hij,hj,hdp,hd,hform,hbj,hiff,hearly,hlo,hhi⟩ := next_boundary_step i hb
  by_cases hjN : j ≤ N
  · have hCj := counter_endpoint C hstep i j hi hij hearly
    by_cases hunit : unitGap j
    · have hd1 := hiff.mp hunit
      have hEp : a i = 2^(v+2) := by simpa [hd1, pow_add, Nat.mul_comm] using hform
      have hv : c ≤ v := by
        by_contra hn
        have hlt : (2 : Nat)^(v+2)  <  2^(c+2) :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
        omega
      have hCj' : C j=c+1 := by simpa [hCi,hunit] using hCj
      have hpow' : 2^(c+1+2) ≤ a j := by
        have hp : (2 : Nat)^(c+1+2) = 2*2^(c+2) := by
          rw [show c+1+2=(c+2)+1 by omega, pow_succ]; ring
        rw [hp]
        omega
      have hindex' : (c+1)^2+5*(c+1)+4 ≤ 2*j := by nlinarith
      exact counter_bound C hstep N j (c+1) (by omega) hjN hbj hCj' hpow' hindex'
    · have hCj' : C j=c := by simpa [hCi,hunit] using hCj
      exact counter_bound C hstep N j c (by omega) hjN hbj hCj' (by omega) (by nlinarith)
  · have hCN : C N=c := (counter_const C hstep i N hiN
      (fun t ht htN => hearly t ht (by omega))).trans hCi
    rw [hCN]
    nlinarith
termination_by N-i
decreasing_by all_goals omega

set_option maxHeartbeats 800000 in
theorem late_gap_card_bound (N : Nat) (hN : 2 ≤ N) :
    let J := ((Finset.range (N+1)).filter (fun t => 2 < t ∧ unitGap t)).card
    J^2+5*J+4  ≤  2*N := by
  classical
  let C := fun n : Nat => ((Finset.range (n+1)).filter (fun t => 2 < t ∧ unitGap t)).card
  have hstep (n : Nat) : C (n+1) = C n + if 2 < n+1 ∧ unitGap (n+1) then 1 else 0 := by
    dsimp [C]
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : 2 < n+1 ∧ unitGap (n+1)
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg h]
      simp
  have hc2 : C 2=0 := by decide
  exact counter_bound C hstep N 2 0 (by decide) hN
    (by decide) hc2 (by decide) (by decide)

theorem late_gap_card_le_sqrt (N : Nat) :
    ((Finset.range (N+1)).filter (fun t => 2 < t ∧ unitGap t)).card  ≤  Nat.sqrt (2*N) := by
  by_cases hN : 2 ≤ N
  · have h := late_gap_card_bound N hN
    apply Nat.le_sqrt.mpr
    dsimp at h
    nlinarith
  · interval_cases N <;> decide

theorem all_gap_card_le_sqrt (N : Nat) :
    ((Finset.range (N+1)).filter unitGap).card  ≤  2+Nat.sqrt (2*N) := by
  classical
  let T := (Finset.range (N+1)).filter (fun t => 2 < t ∧ unitGap t)
  have hsub : (Finset.range (N+1)).filter unitGap ⊆ ({1,2} : Finset Nat) ∪ T := by
    intro t ht
    obtain ⟨htr, hgap⟩ := Finset.mem_filter.mp ht
    by_cases hbig : 2 < t
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htr,hbig,hgap⟩)
    · have hn0 : t≠0 := by intro h; subst t; exact (by decide : ¬ unitGap 0) hgap
      have hsmall : t=1 ∨ t=2 := by omega
      exact Finset.mem_union_left _ (by simpa using hsmall)
  calc
    _  ≤  (({1,2} : Finset Nat) ∪ T).card := Finset.card_le_card hsub
    _  ≤  ({1,2} : Finset Nat).card+T.card := Finset.card_union_le _ _
    _ = 2+T.card := by norm_num
    _  ≤  2+Nat.sqrt (2*N) := Nat.add_le_add_left (late_gap_card_le_sqrt N) 2

/- An unconditional square-root counting bound for the exact conjecture predicate. -/
theorem unit_gap_count (N : Nat) :
    ((Finset.range (N+1)).filter (fun n =>
      a (n+1)=a n+1 ∨ a n=a (n+1)+1)).card  ≤  2+Nat.sqrt (2*N) := by
  simpa only [unitGap, gap, or_comm] using all_gap_card_le_sqrt N

end HalfFibGapCount
