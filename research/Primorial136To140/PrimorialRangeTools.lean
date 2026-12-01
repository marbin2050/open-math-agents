import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Small prime-count and list-fold tools used by the first A038771 batch

These six generic declarations retain the proof bodies from the frozen
index135 arithmetic source, adapted from speech115's index134 proof,
commit 7ad89ab7f7b72af0021bb3f57d44c296e5eb17c2. The count-table
method is credited there to LostBee (PR44922). No earlier-index tables,
results, cube lemmas, or unused certificate helpers are included here.
-/
namespace PrimorialRange.Tools
open Finset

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


end PrimorialRange.Tools
