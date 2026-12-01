import PrimorialIndex135

/-!
# The exact least offset at A038771 index 135

The cover and Fermat argument is adapted from speech115's index-134
proof at commit 7ad89ab7f7b72af0021bb3f57d44c296e5eb17c2.
The three factor lemmas originate in the project reduction
OeisA38771.conjecture1.R1.H2.R1. The 91 candidates and the new
primality certificate are independently checked in the kernel here.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace PrimorialIndex135
open Finset
open OeisA38771 (a)

private theorem factor_ge_next {n c q : ℕ} (hq : q.Prime) (d : q ∣ c)
    (cp : 0 < c) (hc : ((∏ i ∈ range n, Nat.nth Nat.Prime i) + c).Prime) : Nat.nth Nat.Prime n ≤ q := by
  by_contra! lt
  have below : Nat.count Nat.Prime q < n := by
    have hcount := (Nat.count_le_iff_le_nth (p := Nat.Prime)
      Nat.infinite_setOfPred_prime).mpr (show q < Nat.nth Nat.Prime n from lt)
    rw [Nat.count_succ, if_pos hq] at hcount
    omega
  have dvdP : q ∣ (∏ i ∈ range n, Nat.nth Nat.Prime i) := by
    rw [← Nat.nth_count hq]
    exact Finset.dvd_prod_of_mem (fun i ↦ Nat.nth Nat.Prime i) (mem_range.mpr below)
  have eq := (Nat.prime_dvd_prime_iff_eq hq hc).mp (dvd_add dvdP d)
  have Qpos : 0 < (∏ i ∈ range n, Nat.nth Nat.Prime i) := Finset.prod_pos fun j _ ↦ (Nat.prime_nth_prime j).pos
  have qle := Nat.le_of_dvd cp d
  omega

private theorem least_admissible (n : ℕ) :
    1 < OeisA38771.a n ∧ ¬ (OeisA38771.a n).Prime ∧
      ((∏ i ∈ range n, Nat.nth Nat.Prime i) + OeisA38771.a n).Prime := by
  let S : Set ℕ := {c | (c > 1 ∧ ¬ c.Prime) ∧ ((∏ i ∈ range n, Nat.nth Nat.Prime i) + c).Prime}
  have nonempty : S.Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    have hz : OeisA38771.a n = 0 := by
      change sInf S = 0
      rw [he, Nat.sInf_empty]
    exact (OeisA38771.a_n_exists n) hz
  have h := Nat.sInf_mem nonempty
  change (OeisA38771.a n > 1 ∧ ¬ (OeisA38771.a n).Prime) ∧
    ((∏ i ∈ range n, Nat.nth Nat.Prime i) + OeisA38771.a n).Prime at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem below_cube {n c : ℕ} (hc : 1 < c) (hnp : ¬ c.Prime)
    (hQ : ((∏ i ∈ range n, Nat.nth Nat.Prime i) + c).Prime) (hsize : c < Nat.nth Nat.Prime n ^ 3) :
    ∃ q r : ℕ, (q.Prime ∧ r.Prime ∧ Nat.nth Nat.Prime n ≤ q ∧ Nat.nth Nat.Prime n ≤ r ∧
      ((∏ i ∈ range n, Nat.nth Nat.Prime i) + q * r).Prime) ∧ c = q * r := by
  let q := c.minFac
  let r := c / q
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have dq : q ∣ c := Nat.minFac_dvd c
  have fac : c = q * r := (Nat.mul_div_cancel' dq).symm
  have dr : r ∣ c := ⟨q, by rw [fac, mul_comm]⟩
  have qlb := factor_ge_next hq dq (by omega) hQ
  have rlarge : 1 < r := by
    by_contra! h
    have rpos : 0 < r := Nat.pos_of_ne_zero fun hz ↦ by
      simp [hz] at fac
      omega
    have hone : r = 1 := le_antisymm h (Nat.succ_le_of_lt rpos)
    apply hnp
    have eq : c = q := by simpa [hone] using fac
    exact eq.symm ▸ hq
  have hr : r.Prime := by
    by_contra h
    have hrmin : r.minFac.Prime := Nat.minFac_prime (by omega)
    have lb := factor_ge_next hrmin ((Nat.minFac_dvd r).trans dr) (by omega) hQ
    have rlb : Nat.nth Nat.Prime n ^ 2 ≤ r :=
      (Nat.pow_le_pow_left lb 2).trans (by simpa [pow_two] using
        (Nat.minFac_sq_le_self (show 0 < r by omega) h))
    have hbig : Nat.nth Nat.Prime n ^ 3 ≤ c := by
      rw [fac, pow_succ, mul_comm (Nat.nth Nat.Prime n ^ 2)]
      exact Nat.mul_le_mul qlb rlb
    omega
  exact ⟨q, r, ⟨hq, hr, qlb, factor_ge_next hr dr (by omega) hQ, fac ▸ hQ⟩, fac⟩

private abbrev primorial135 : ℕ := 1256271512313043423237722311174402487167520661981457385785572910014238122506454848361556764353126563653370257082904247168558387049335951393103912620121227888352561492140523064895777757653725223030191130405792120205894227000525566238935954845029000327000894791119529034896804994608593697802850593008783781866007989070170

private theorem q_value :
    (∏ j ∈ range 135, Nat.nth Nat.Prime j) = primorial135 := by
  rw [prod_nth 135 (by decide), Qf_eq 135 (by decide)]
  decide +kernel

private theorem p_value : Nat.nth Nat.Prime 135 = 769 := by
  rw [nth_P 135 (by decide)]
  decide +kernel

private def candidates : List ℕ :=
  [591361, 594437, 597529, 605203, 608351, 612893, 616081, 619369, 622121, 623659, 625357, 626903, 627239, 631349, 632887, 634633, 635209, 635963, 636179, 636683, 637501, 638257, 639271, 640817, 644773, 645191, 646127, 646367, 647701, 648547, 650849, 652423, 654337, 654481, 655931, 655957, 656099, 657721, 659033, 659119, 659369, 660293, 660571, 660713, 662461, 663647, 664007, 664189, 665807, 665831, 667099, 667453, 668683, 669043, 670661, 670697, 671311, 672319, 674041, 674413, 674459, 675683, 676033, 677329, 677489, 677921, 678751, 678967, 679027, 679181, 679841, 680429, 680609, 680621, 681013, 682103, 682267, 682559, 683029, 683929, 684623, 685583, 685651, 687241, 687811, 688819, 690077, 690199, 690497, 691783, 693313]

private theorem cover : ∀ i j : Fin 133,
    (isPrimeB (769+i.val) && isPrimeB (769+j.val) &&
      ((769+i.val)*(769+j.val) < 693347)) →
    (769+i.val)*(769+j.val) ∈ candidates := by decide +kernel

private noncomputable def failsFermat (c : ℕ) : Bool :=
  let m := primorial135 + c
  decide (m - 1 < 2 ^ 1060) && !(PfA38771.pm 1060 2 (m-1) m == 1)

private theorem all_fail : candidates.all failsFermat = true := by decide +kernel

set_option exponentiation.threshold 2048 in
theorem exact_value_135 : a 135 = 693347 := by
  apply le_antisymm upper_bound_135
  by_contra! hlt
  obtain ⟨hs, hn, hp⟩ := least_admissible 135
  have hc : a 135 < Nat.nth Nat.Prime 135 ^ 3 := by rw [p_value]; omega
  obtain ⟨q,r,⟨hq,hr,lq,lr,_⟩,he⟩ := below_cube hs hn hp hc
  rw [p_value] at lq lr
  rw [he] at hlt
  have qb := (Nat.mul_le_mul_left q lr).trans_lt hlt
  have rb := (Nat.mul_le_mul_right r lq).trans_lt hlt
  let i : Fin 133 := ⟨q-769, by omega⟩
  let j : Fin 133 := ⟨r-769, by omega⟩
  have qi : 769+i.val = q := by dsimp [i]; omega
  have rj : 769+j.val = r := by dsimp [j]; omega
  have cov := cover i j
  rw [qi,rj] at cov
  have mem := cov (by simp [(isPrimeB_iff _).2 hq, (isPrimeB_iff _).2 hr, hlt])
  have fail := (List.all_eq_true.mp all_fail) _ mem
  rw [q_value, he] at hp
  let m := primorial135+q*r
  change m.Prime at hp
  have big : 2 < m := by dsimp [m, primorial135]; omega
  have cop : Nat.Coprime 2 m := (hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (by decide) big)).symm
  have fermat : 2^(m-1) % m = 1 := by
    have hh := Nat.ModEq.pow_card_sub_one_eq_one hp cop
    change 2^(m-1) % m = 1 % m at hh
    exact hh.trans (Nat.mod_eq_of_lt (by omega))
  change (decide (m-1 < 2^1060) && !(PfA38771.pm 1060 2 (m-1) m == 1)) = true at fail
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at fail
  exact fail.2 ((PfA38771.pm_eq _ _ _ _ fail.1).trans fermat)


end PrimorialIndex135
