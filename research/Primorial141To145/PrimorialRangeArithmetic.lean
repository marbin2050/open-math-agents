import FormalConjectures.OEIS.«38771»
import PrimorialRangeTools
import PrimorialRangeVerifier

/-!
# Shared arithmetic for A038771 indices 136 through 140

The cube and factor arguments, count-table verifier and Fermat bridge
are adapted from speech115's index-134 proof at commit
7ad89ab7f7b72af0021bb3f57d44c296e5eb17c2 and the project reductions
credited in PrimorialIndex135.md. Only the six required generic table/fold tools are extracted.
Only one shared copy of the arithmetic and primality verifier is used.
-/

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

namespace PrimorialRange
open Finset
open PrimorialRange.Tools (isPrimeB isPrimeB_iff ctOK ctOK_spec Ql Ql_eq)

def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811]
def CT : List ℕ := [0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57, 57, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 84, 84, 84, 84, 84, 84, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 88, 88, 88, 88, 89, 89, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 96, 96, 96, 96, 96, 96, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 98, 98, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 100, 100, 100, 100, 100, 100, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 104, 104, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 109, 109, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 112, 112, 112, 112, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 116, 116, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 120, 120, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 124, 124, 124, 124, 124, 124, 124, 124, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 128, 128, 128, 128, 128, 128, 129, 129, 129, 129, 129, 129, 130, 130, 130, 130, 130, 130, 131, 131, 131, 131, 132, 132, 132, 132, 132, 132, 132, 132, 133, 133, 133, 133, 133, 133, 134, 134, 134, 134, 135, 135, 135, 135, 135, 135, 135, 135, 136, 136, 136, 136, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 137, 138, 138, 138, 138, 138, 138, 138, 138, 138, 138, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 139, 140, 140]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ct_ok : ctOK CT 0 = true ∧ CT.length = 812 ∧ CT.getD 0 0 = 0 := by decide +kernel

theorem count_CT (m : ℕ) (hm : m ≤ 811) : Nat.count Nat.Prime m = CT.getD m 0 := by
  obtain ⟨hc, hl, h0⟩ := ct_ok
  induction m with
  | zero => rw [Nat.count_zero]; exact h0.symm
  | succ m ih =>
    rw [Nat.count_succ, ih (by omega), ctOK_spec CT 0 m hc (by omega), zero_add]
    congr 1
    cases hb : isPrimeB m
    · have : ¬ m.Prime := fun hp => by rw [(isPrimeB_iff m).mpr hp] at hb; exact absurd hb (by decide)
      simp [this]
    · simp [(isPrimeB_iff m).mp hb]

noncomputable def pB : Bool :=
  (List.range 141).all (fun j =>
    isPrimeB (P.getD j 0) && Nat.beq (CT.getD (P.getD j 0) 0) j && Nat.ble (P.getD j 0) 811)

theorem pB_ok : pB = true := by decide +kernel

theorem nth_P (j : ℕ) (hj : j < 141) : Nat.nth Nat.Prime j = P.getD j 0 := by
  have h := pB_ok
  simp only [pB, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp, hc⟩, hle⟩ := h j hj
  have hc' : Nat.count Nat.Prime (P.getD j 0) = j := by rw [count_CT _ hle]; exact hc
  conv_lhs => rw [← hc']
  exact Nat.nth_count ((isPrimeB_iff _).mp hp)

/-- The primorial `p_0 ⋯ p_(n-1)`, computed from the table. -/
def Qf (n : ℕ) : ℕ := ∏ j ∈ range n, P.getD j 0

theorem prod_nth (n : ℕ) (hn : n ≤ 140) : ∏ j ∈ range n, Nat.nth Nat.Prime j = Qf n :=
  Finset.prod_congr rfl fun j hj => nth_P j (by simp at hj; omega)

/-- The same primorial as a running product over the list `P` (cheap for the kernel). -/
def Ql : List ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | [], _ + 1, acc => acc
  | p :: l, k + 1, acc => Ql l k (acc * p)

theorem Ql_eq (l : List ℕ) (k acc : ℕ) (hk : k ≤ l.length) :
    Ql l k acc = acc * ∏ j ∈ range k, l.getD j 0 := by
  induction l generalizing k acc with
  | nil =>
    cases k with
    | zero => simp [Ql]
    | succ k => simp at hk
  | cons p l ih =>
    cases k with
    | zero => simp [Ql]
    | succ k =>
      rw [Ql, ih k _ (by simp at hk; omega), Finset.prod_range_succ']
      simp [mul_comm, mul_left_comm, mul_assoc]

theorem Qf_eq (n : ℕ) (hn : n ≤ 141) : Qf n = Ql P n 1 := by
  rw [Ql_eq P n 1 (by rw [show P.length = 141 by rfl]; exact hn), one_mul, Qf]




theorem factor_ge_next {n c q : ℕ} (hq : q.Prime) (d : q ∣ c)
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

theorem least_admissible (n : ℕ) :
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

theorem below_cube {n c : ℕ} (hc : 1 < c) (hnp : ¬ c.Prime)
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

/-- A failed Fermat congruence, computed with proved binary exponentiation. -/
noncomputable def failsFermat (Q k c : ℕ) : Bool :=
  decide (Q+c-1 < 2^k) && !(PrimorialRange.Pocklington.pm k 2 (Q+c-1) (Q+c) == 1)

theorem not_prime_of_failed_fermat {Q k c : ℕ}
    (h : failsFermat Q k c = true) (hlarge : 2 < Q+c) : ¬ (Q+c).Prime := by
  intro hp
  have cop : Nat.Coprime 2 (Q+c) :=
    (hp.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt (by decide) hlarge)).symm
  have fermat : 2^(Q+c-1) % (Q+c) = 1 := by
    have hh := Nat.ModEq.pow_card_sub_one_eq_one hp cop
    change 2^(Q+c-1) % (Q+c) = 1 % (Q+c) at hh
    exact hh.trans (Nat.mod_eq_of_lt (by omega))
  simp only [failsFermat, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact h.2 ((PrimorialRange.Pocklington.pm_eq _ _ _ _ h.1).trans fermat)

theorem mem_of_prime_product_cover {p c width : ℕ} {candidates : List ℕ}
    (hcap : c ≤ p*(p+width))
    (hcover : ∀ i j : Fin width,
      (isPrimeB (p+i.val) && isPrimeB (p+j.val) &&
        ((p+i.val)*(p+j.val) < c)) → (p+i.val)*(p+j.val) ∈ candidates)
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (lq : p ≤ q) (lr : p ≤ r)
    (small : q*r < c) : q*r ∈ candidates := by
  have qb := (Nat.mul_le_mul_left q lr).trans_lt small
  have rb := (Nat.mul_le_mul_right r lq).trans_lt small
  have qbound : q < p+width := by
    by_contra! h
    have hh := Nat.mul_le_mul_right p h
    have : c ≤ q*p := hcap.trans (by simpa [mul_comm] using hh)
    omega
  have rbound : r < p+width := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p h
    have : c ≤ p*r := hcap.trans hh
    omega
  let i : Fin width := ⟨q-p, by omega⟩
  let j : Fin width := ⟨r-p, by omega⟩
  have qi : p+i.val=q := by dsimp [i]; omega
  have rj : p+j.val=r := by dsimp [j]; omega
  have cov := hcover i j
  rw [qi,rj] at cov
  exact cov (by simp [(isPrimeB_iff _).2 hq, (isPrimeB_iff _).2 hr, small])

/-- Certify the actual catalog minimum from one prime sum and a finite cover. -/
theorem exact_from_finite_cover (n c p Q k width : ℕ) (candidates : List ℕ)
    (hQ : (∏ j ∈ range n, Nat.nth Nat.Prime j) = Q)
    (hp : Nat.nth Nat.Prime n = p) (large : 1<c) (composite : ¬ c.Prime)
    (primeSum : (Q+c).Prime) (small : c<p^3) (hcap : c≤p*(p+width))
    (hcover : ∀ i j : Fin width,
      (isPrimeB (p+i.val) && isPrimeB (p+j.val) &&
        ((p+i.val)*(p+j.val) < c)) → (p+i.val)*(p+j.val) ∈ candidates)
    (hfail : candidates.all (failsFermat Q k) = true) : OeisA38771.a n=c := by
  have up : OeisA38771.a n≤c := by
    unfold OeisA38771.a
    apply Nat.sInf_le
    exact ⟨⟨large,composite⟩,by simpa only [hQ] using primeSum⟩
  apply le_antisymm up
  by_contra! hlt
  obtain ⟨hs,hn,ha⟩ := least_admissible n
  have hc : OeisA38771.a n < Nat.nth Nat.Prime n^3 := by
    rw [hp]
    exact hlt.trans small
  obtain ⟨q,r,⟨hq,hr,lq,lr,_⟩,he⟩ := below_cube hs hn ha hc
  rw [hp] at lq lr
  have pairSmall : q*r<c := by simpa only [he] using hlt
  have mem := mem_of_prime_product_cover hcap hcover hq hr lq lr pairSmall
  have fail := (List.all_eq_true.mp hfail) _ mem
  rw [hQ,he] at ha
  apply not_prime_of_failed_fermat fail ?_ ha
  have hqr : 4≤q*r := by simpa using Nat.mul_le_mul hq.two_le hr.two_le
  omega

end PrimorialRange
