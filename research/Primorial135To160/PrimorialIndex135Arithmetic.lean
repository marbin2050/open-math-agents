import FormalConjectures.OEIS.«38771»

/-!
# Cube-bound criterion and prime indexing for A038771 at index 135

Adapted from speech115's index-134 source, commit
7ad89ab7f7b72af0021bb3f57d44c296e5eb17c2. The generic cube-bound
lemmas originate in OeisA38771.conjecture2.R1.H1.R1; the count-table
method originates in the H4 proof credited there to LostBee (PR 44922).
Only the concrete tables and bounds are extended here, through prime 769.
-/
namespace PrimorialIndex135
open Finset
/- The two cube-bound lemmas are from open-math-agents reduction
OeisA38771.conjecture2.R1.H1.R1. The prime-index check adapts the H4 proof
by extending the table methodology credited to LostBee (PR 44922). -/
theorem semiprime_below_cube {m p : ℕ} (hm : 1 < m) (composite : ¬m.Prime)
    (lower : p ≤ m.minFac) (upper : m < p ^ 3) : m.IsSemiprime := by
  have prime := Nat.minFac_prime (by omega : m ≠ 1)
  obtain ⟨d, eq⟩ := Nat.minFac_dvd m
  have positive : 0 < d := by
    by_contra! bad
    have zero : d = 0 := by omega
    rw [zero, Nat.mul_zero] at eq
    omega
  have nonunit : d ≠ 1 := by
    intro hd
    have same : m = m.minFac := by simpa only [hd, Nat.mul_one] using eq
    exact composite (same.symm ▸ prime)
  have dprime : d.Prime := by
    by_contra bad
    have dq := Nat.minFac_prime nonunit
    have divides : d ∣ m := ⟨m.minFac, eq.trans (Nat.mul_comm _ _)⟩
    have factor := Nat.minFac_le_of_dvd dq.two_le ((Nat.minFac_dvd d).trans divides)
    have square := Nat.minFac_sq_le_self positive bad
    have product : p * p^2 ≤ m.minFac * d :=
      Nat.mul_le_mul lower ((Nat.pow_le_pow_left (lower.trans factor) 2).trans square)
    have cubed : p^3 ≤ m := by
      calc
        p^3 = p * p^2 := by ring
        _ ≤ m.minFac * d := product
        _ = m := eq.symm
    exact (not_lt_of_ge cubed) upper
  exact eq.symm ▸ prime.mul_isAlmostPrime_two dprime

theorem of_upper_witness {n c : ℕ} (large : 1 < c) (composite : ¬c.Prime)
    (primeSum : ((∏ j ∈ Finset.range n, Nat.nth Nat.Prime j) + c).Prime)
    (small : c < (Nat.nth Nat.Prime n)^3) : (OeisA38771.a n).IsSemiprime := by
  let S : Set ℕ := {b | (1 < b ∧ ¬b.Prime) ∧ ((∏ j ∈ Finset.range n, Nat.nth Nat.Prime j) + b).Prime}
  have member : c∈S := ⟨⟨large,composite⟩,primeSum⟩
  have least := Nat.sInf_mem (show S.Nonempty from ⟨c,member⟩)
  change (1 < sInf S ∧ ¬(sInf S).Prime) ∧ ((∏ j ∈ Finset.range n, Nat.nth Nat.Prime j) + sInf S).Prime at least
  change (sInf S).IsSemiprime
  have cap : sInf S < (Nat.nth Nat.Prime n)^3 := lt_of_le_of_lt (Nat.sInf_le member) small
  apply semiprime_below_cube least.1.1 least.1.2 _ cap
  have size := least.1.1
  have fac := Nat.minFac_prime (by omega : sInf S ≠ 1)
  by_contra! early
  have count := (Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime).mpr early
  rw [Nat.count_succ, if_pos fac] at count
  have divprod : (sInf S).minFac ∣ (∏ j ∈ Finset.range n, Nat.nth Nat.Prime j) := by
    conv_lhs => rw [← Nat.nth_count fac]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
  have divisor := dvd_add divprod (Nat.minFac_dvd (sInf S))
  have equal := (Nat.prime_dvd_prime_iff_eq fac least.2).mp divisor
  have le := Nat.minFac_le (show 0 < sInf S by omega)
  have pos : 0 < (∏ j ∈ Finset.range n, Nat.nth Nat.Prime j) :=
    Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  omega


/- The following prime index lemmas extend the H4 tables by two primes. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769]
def CT : List ℕ := [0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57, 57, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83, 83, 84, 84, 84, 84, 84, 84, 85, 85, 85, 85, 86, 86, 86, 86, 86, 86, 87, 87, 87, 87, 87, 87, 87, 87, 88, 88, 88, 88, 89, 89, 90, 90, 90, 90, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 91, 92, 92, 92, 92, 92, 92, 92, 92, 93, 93, 93, 93, 94, 94, 94, 94, 94, 94, 94, 94, 95, 95, 95, 95, 96, 96, 96, 96, 96, 96, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 97, 98, 98, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 100, 100, 100, 100, 100, 100, 101, 101, 101, 101, 101, 101, 101, 101, 101, 101, 102, 102, 102, 102, 102, 102, 103, 103, 103, 103, 103, 103, 104, 104, 105, 105, 105, 105, 105, 105, 106, 106, 106, 106, 106, 106, 106, 106, 106, 106, 107, 107, 107, 107, 107, 107, 108, 108, 108, 108, 108, 108, 109, 109, 110, 110, 110, 110, 110, 110, 111, 111, 111, 111, 111, 111, 112, 112, 112, 112, 113, 113, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 114, 115, 115, 115, 115, 115, 115, 115, 115, 115, 115, 116, 116, 117, 117, 117, 117, 118, 118, 118, 118, 118, 118, 119, 119, 119, 119, 119, 119, 120, 120, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 121, 122, 122, 122, 122, 123, 123, 123, 123, 123, 123, 124, 124, 124, 124, 124, 124, 124, 124, 125, 125, 125, 125, 125, 125, 125, 125, 125, 125, 126, 126, 126, 126, 126, 126, 126, 126, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 128, 128, 128, 128, 128, 128, 128, 128, 129, 129, 129, 129, 129, 129, 130, 130, 130, 130, 130, 130, 131, 131, 131, 131, 132, 132, 132, 132, 132, 132, 132, 132, 133, 133, 133, 133, 133, 133, 134, 134, 134, 134, 135, 135, 135, 135, 135, 135, 135, 135]
-- Small primes by trial division (used only below 769)

def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range (Nat.sqrt n + 1)).all (fun m => Nat.blt m 2 || Nat.blt 0 (n % m))

theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hle : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hsq
    have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases h n.minFac (by omega) with h | h
    · exact absurd hm.two_le (by omega)
    · omega
  · intro hp
    refine ⟨hp.two_le, fun m hm => ?_⟩
    by_cases h2 : m < 2
    · exact Or.inl h2
    · right
      by_contra h0
      have hd : m ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd m hd with h | h
      · omega
      · have := Nat.sqrt_lt_self (show 1 < n by have := hp.two_le; omega)
        omega

-- Counting primes below 769 against the table CT

/-- Consecutive entries of a count table differ by the primality of their index. -/
def ctOK : List ℕ → ℕ → Bool
  | a :: b :: rest, m => Nat.beq b (a + cond (isPrimeB m) 1 0) && ctOK (b :: rest) (m + 1)
  | _, _ => true

theorem ctOK_spec : ∀ (l : List ℕ) (m i : ℕ), ctOK l m = true → i + 1 < l.length →
    l.getD (i + 1) 0 = l.getD i 0 + cond (isPrimeB (m + i)) 1 0
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, m, i, hc, hi => by
    simp only [ctOK, Bool.and_eq_true, Nat.beq_eq] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := ctOK_spec (b :: rest) (m + 1) i hc.2 (by simp at hi ⊢; omega)
      rw [show m + 1 + i = m + (i + 1) by omega] at this
      simpa using this

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem ct_ok : ctOK CT 0 = true ∧ CT.length = 770 ∧ CT.getD 0 0 = 0 := by decide +kernel

theorem count_CT (m : ℕ) (hm : m ≤ 769) : Nat.count Nat.Prime m = CT.getD m 0 := by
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
  (List.range 136).all (fun j =>
    isPrimeB (P.getD j 0) && Nat.beq (CT.getD (P.getD j 0) 0) j && Nat.ble (P.getD j 0) 769)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem pB_ok : pB = true := by decide +kernel

theorem nth_P (j : ℕ) (hj : j < 136) : Nat.nth Nat.Prime j = P.getD j 0 := by
  have h := pB_ok
  simp only [pB, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp, hc⟩, hle⟩ := h j hj
  have hc' : Nat.count Nat.Prime (P.getD j 0) = j := by rw [count_CT _ hle]; exact hc
  conv_lhs => rw [← hc']
  exact Nat.nth_count ((isPrimeB_iff _).mp hp)

/-- The primorial `p_0 ⋯ p_(n-1)`, computed from the table. -/
def Qf (n : ℕ) : ℕ := ∏ j ∈ range n, P.getD j 0

theorem prod_nth (n : ℕ) (hn : n ≤ 135) : ∏ j ∈ range n, Nat.nth Nat.Prime j = Qf n :=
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

theorem Qf_eq (n : ℕ) (hn : n ≤ 136) : Qf n = Ql P n 1 := by
  rw [Ql_eq P n 1 (by rw [show P.length = 136 by rfl]; exact hn), one_mul, Qf]




end PrimorialIndex135
