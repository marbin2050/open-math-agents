import Mathlib

/-!
Exact prime-modulus uniformity for j+2^j. Contributed by @marbin2050
with Codex assistance. The single-prime observation was already recorded
by @perturbedmuffin; the classical context includes Sun and Lavi.
This file formalizes the family without a novelty or universal-prime claim.
-/

namespace PrimeShiftPeriod

private lemma finEquiv_cast (p : ℕ) [NeZero p] (a : Fin p) :
    ZMod.finEquiv p a = (a.val : ZMod p) := by
  cases p with
  | zero => exact Fin.elim0 a
  | succ p => exact (ZMod.natCast_zmod_val (n := p + 1) a).symm

private theorem uniform_aux (p ℓ : ℕ) [Fact p.Prime]
    (hcast : (ℓ : ZMod p) ≠ 0) (hpow : (2 : ZMod p) ^ ℓ = 1)
    (start : ℕ) (r : ZMod p) :
    Fintype.card {j : Fin (p * ℓ) //
      (2 : ZMod p) ^ (start + j.val) + ((start + j.val : ℕ) : ZMod p) = r} = ℓ := by
  let e : Fin (p * ℓ) ≃ Fin ℓ × ZMod p :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      (Equiv.prodShear (Equiv.refl (Fin ℓ)) (fun b =>
        (ZMod.finEquiv p).toEquiv.trans
          ((Equiv.mulLeft₀ (ℓ : ZMod p) hcast).trans
            (Equiv.addRight ((2 : ZMod p) ^ (start + b.val) +
              ((start + b.val : ℕ) : ZMod p)))))))
  have hmap (a : Fin p) (b : Fin ℓ) :
      (e (finProdFinEquiv (a, b))).2 =
        (2 : ZMod p) ^ (start + (finProdFinEquiv (a, b)).val) +
          ((start + (finProdFinEquiv (a, b)).val : ℕ) : ZMod p) := by
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodComm_apply,
      Equiv.prodShear_apply, Equiv.refl_apply]
    change (ℓ : ZMod p) * ZMod.finEquiv p a +
        ((2 : ZMod p) ^ (start + b.val) + ((start + b.val : ℕ) : ZMod p)) =
      (2 : ZMod p) ^ (start + (b.val + ℓ * a.val)) +
        ((start + (b.val + ℓ * a.val) : ℕ) : ZMod p)
    rw [finEquiv_cast]
    rw [show start + (b.val + ℓ * a.val) = start + b.val + ℓ * a.val by omega]
    conv_rhs => rw [pow_add, pow_mul, hpow, one_pow, mul_one]
    push_cast
    ring
  have he (j : Fin (p * ℓ)) : (e j).2 =
      (2 : ZMod p) ^ (start + j.val) + ((start + j.val : ℕ) : ZMod p) := by
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective j
    exact hmap a b
  let ef := e.subtypeEquiv (p := fun j =>
      (2 : ZMod p) ^ (start + j.val) + ((start + j.val : ℕ) : ZMod p) = r)
    (q := fun z => z.2 = r) (fun j => by rw [he j])
  let e₂ : {z : Fin ℓ × ZMod p // z.2 = r} ≃ Fin ℓ :=
    { toFun := fun z => z.1.1
      invFun := fun b => ⟨(b, r), rfl⟩
      left_inv := by rintro ⟨⟨b, v⟩, h⟩; cases h; rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr (ef.trans e₂)).trans (Fintype.card_fin ℓ)

private theorem period_aux (p ℓ : ℕ) (hpow : (2 : ZMod p) ^ ℓ = 1) :
    Function.Periodic (fun j : ℕ => (2 : ZMod p) ^ j + (j : ZMod p)) (p * ℓ) := by
  intro j
  have ht : (2 : ZMod p) ^ (p * ℓ) = 1 := by
    rw [Nat.mul_comm, pow_mul, hpow, one_pow]
  simp [pow_add, ht, Nat.cast_mul]

private lemma two_ne_zero (p : ℕ) (hodd : 2 < p) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

theorem prime_period (p : ℕ) (hp : p.Prime) (hodd : 2 < p) :
    Function.Periodic (fun j : ℕ => (2 : ZMod p) ^ j + (j : ZMod p)) (p * (p - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  exact period_aux p (p - 1) (ZMod.pow_card_sub_one_eq_one (two_ne_zero p hodd))

theorem prime_uniform (p : ℕ) (hp : p.Prime) (hodd : 2 < p) (start : ℕ) (r : ZMod p) :
    Fintype.card {j : Fin (p * (p - 1)) //
      (2 : ZMod p) ^ (start + j.val) + ((start + j.val : ℕ) : ZMod p) = r} = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast : ((p - 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff (p - 1) p).mp h
    have := Nat.le_of_dvd (by omega : 0 < p - 1) hd
    omega
  exact uniform_aux p (p - 1) hcast
    (ZMod.pow_card_sub_one_eq_one (two_ne_zero p hodd)) start r

private theorem order_bounds (p : ℕ) (hp : p.Prime) (hodd : 2 < p) :
    0 < orderOf (2 : ZMod p) ∧ orderOf (2 : ZMod p) < p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos := (isUnit_iff_ne_zero.mpr (two_ne_zero p hodd)).isOfFinOrder.orderOf_pos
  have hle := Nat.le_of_dvd (by omega : 0 < p - 1)
    (ZMod.orderOf_dvd_card_sub_one (two_ne_zero p hodd))
  exact ⟨hpos, by omega⟩

theorem prime_short_period_eq (p : ℕ) (hp : p.Prime) (hodd : 2 < p) :
    Nat.lcm p (orderOf (2 : ZMod p)) = p * orderOf (2 : ZMod p) := by
  have hb := order_bounds p hp hodd
  exact ((hp.coprime_iff_not_dvd).mpr
    (Nat.not_dvd_of_pos_of_lt hb.1 hb.2)).lcm_eq_mul

theorem prime_short_period (p : ℕ) (hp : p.Prime) (hodd : 2 < p) :
    Function.Periodic (fun j : ℕ => (2 : ZMod p) ^ j + (j : ZMod p))
      (Nat.lcm p (orderOf (2 : ZMod p))) := by
  rw [prime_short_period_eq p hp hodd]
  exact period_aux p _ (pow_orderOf_eq_one _)

theorem prime_short_bound (p : ℕ) (hp : p.Prime) (hodd : 2 < p) :
    Nat.lcm p (orderOf (2 : ZMod p)) ≤ p ^ 2 := by
  rw [prime_short_period_eq p hp hodd, pow_two]
  exact Nat.mul_le_mul_left p (order_bounds p hp hodd).2.le

theorem prime_short_uniform (p : ℕ) (hp : p.Prime) (hodd : 2 < p)
    (start : ℕ) (r : ZMod p) :
    Fintype.card {j : Fin (Nat.lcm p (orderOf (2 : ZMod p))) //
      (2 : ZMod p) ^ (start + j.val) + ((start + j.val : ℕ) : ZMod p) = r} =
        Nat.lcm p (orderOf (2 : ZMod p)) / p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [prime_short_period_eq p hp hodd, Nat.mul_div_cancel_left _ hp.pos]
  have hb := order_bounds p hp hodd
  have hcast : ((orderOf (2 : ZMod p) : ℕ) : ZMod p) ≠ 0 := by
    intro h
    exact Nat.not_dvd_of_pos_of_lt hb.1 hb.2
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  exact uniform_aux p (orderOf (2 : ZMod p)) hcast (pow_orderOf_eq_one _) start r

end PrimeShiftPeriod
