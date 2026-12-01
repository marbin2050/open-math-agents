import OMAReductions.R_oeis_a056921_R1

/-!
Exact divisibility classes modulo 5 and 25 for the upstream A056921 sequence.
The antiperiod is the published R1 result by @mrsirrisrm. Related prior
formal work in PR #148477 removes a factor of five from a least exception;
the result here gives both directions for every positive multiplier.
-/

namespace RecurrenceFive

open OMA.S_oeis_a056921 OMA.R_oeis_a056921_R1

/-- An iterative evaluator avoids expanding the two-branch recurrence. -/
def modularPair (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1 % m)
  | n + 1 =>
    let p := modularPair m n
    (p.2, (if (n + 2) % 2 = 0 then (n + 2) / 2 * p.2 + p.1 else p.2 + p.1) % m)

lemma modularPair_correct (m n : ℕ) : modularPair m n = (a n % m, a (n + 1) % m) := by
  induction n with
  | zero => simp [modularPair, a]
  | succ n ih =>
    rw [modularPair, ih]
    apply Prod.ext
    · rfl
    · change (if (n + 2) % 2 = 0 then (n + 2) / 2 * (a (n + 1) % m) + a n % m
          else a (n + 1) % m + a n % m) % m = a (n + 2) % m
      conv_rhs => rw [a]
      split_ifs <;> simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

lemma table_five : ∀ j : Fin 20,
    (modularPair 5 j.val).1 = 0 ↔ j.val = 0 ∨ j.val = 4 ∨ j.val = 15 ∨ j.val = 18 := by
  decide +kernel

lemma table_twenty_five : ∀ j : Fin 100,
    (modularPair 25 j.val).1 = 0 ↔
      j.val = 0 ∨ j.val = 18 ∨ j.val = 40 ∨ j.val = 95 ∨ j.val = 98 := by
  decide +kernel

lemma divisor_antiperiod {m : ℕ} (hm : Odd m) (j : ℕ) :
    m ∣ a (j + 4 * m) ↔ m ∣ a j := by
  obtain ⟨f, hf0, hf1, hf2⟩ := exists_f
  obtain ⟨D, hD0, hDs⟩ := exists_D (ZMod m)
  have h := a_antiperiod f hf0 hf1 hf2 D hD0 hDs hm j
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, h, neg_eq_zero]

lemma divisor_mod {m : ℕ} (hm : Odd m) (j : ℕ) :
    m ∣ a j ↔ m ∣ a (j % (4 * m)) := by
  have hp : Function.Periodic (fun j => m ∣ a j) (4 * m) := by
    intro j
    exact propext (divisor_antiperiod hm j)
  exact (eq_iff_iff.mp (hp.map_mod_nat j)).symm

theorem five_dvd_iff (j : ℕ) :
    5 ∣ a j ↔ j % 20 = 0 ∨ j % 20 = 4 ∨ j % 20 = 15 ∨ j % 20 = 18 := by
  rw [divisor_mod (by decide : Odd 5) j]
  have ht := table_five ⟨j % 20, Nat.mod_lt _ (by decide)⟩
  rw [modularPair_correct] at ht
  exact Nat.dvd_iff_mod_eq_zero.trans ht

theorem twenty_five_dvd_iff (j : ℕ) :
    25 ∣ a j ↔ j % 100 = 0 ∨ j % 100 = 18 ∨ j % 100 = 40 ∨
      j % 100 = 95 ∨ j % 100 = 98 := by
  rw [divisor_mod (by decide : Odd 25) j]
  have ht := table_twenty_five ⟨j % 100, Nat.mod_lt _ (by decide)⟩
  rw [modularPair_correct] at ht
  exact Nat.dvd_iff_mod_eq_zero.trans ht

lemma five_dvd_at_five_mul_sub_one {k : ℕ} (hk : 0 < k) :
    5 ∣ a (5 * k - 1) ↔ k % 4 = 1 := by
  rw [five_dvd_iff]
  omega

lemma twenty_five_not_dvd_at_five_mul_sub_one {k : ℕ} (hk : 0 < k) :
    ¬ 25 ∣ a (5 * k - 1) := by
  rw [twenty_five_dvd_iff]
  omega

lemma divisor_transport {k : ℕ} (hk : 0 < k) (hr : k % 4 = 1) :
    k ∣ a (5 * k - 1) ↔ k ∣ a (k - 1) := by
  have ho : Odd k := ⟨k / 2, by omega⟩
  have h := divisor_antiperiod ho (k - 1)
  rwa [show k - 1 + 4 * k = 5 * k - 1 by omega] at h

/-- The exact factor-of-five transfer, including the valid k=1 case. -/
theorem five_mul_dvd_iff {k : ℕ} (hk : 0 < k) :
    5 * k ∣ a (5 * k - 1) ↔ ¬ 5 ∣ k ∧ k % 4 = 1 ∧ k ∣ a (k - 1) := by
  constructor
  · intro hd
    have h5 : 5 ∣ a (5 * k - 1) := (show 5 ∣ 5 * k from ⟨k, rfl⟩).trans hd
    have hkd : k ∣ a (5 * k - 1) := (show k ∣ 5 * k from ⟨5, by omega⟩).trans hd
    have hr := (five_dvd_at_five_mul_sub_one hk).mp h5
    refine ⟨?_, hr, (divisor_transport hk hr).mp hkd⟩
    intro h5k
    have h25 : 25 ∣ 5 * k := by
      obtain ⟨t, ht⟩ := h5k
      use t
      omega
    exact twenty_five_not_dvd_at_five_mul_sub_one hk (h25.trans hd)
  · rintro ⟨h5k, hr, hkd⟩
    have hc : Nat.Coprime 5 k :=
      (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5k
    exact hc.mul_dvd_of_dvd_of_dvd ((five_dvd_at_five_mul_sub_one hk).mpr hr)
      ((divisor_transport hk hr).mpr hkd)

end RecurrenceFive
