import Mathlib

/-!
Fixed-cofactor uniqueness for simultaneous positive jumps of phi and sigma.
The strict phi*sigma bound is the classical Euler-product identity used in
Choudhury--Wei, arXiv:2606.10331v4, section 3. Desk note 515145 previously
used the fixed-cofactor linear system in a bounded numerical search.
-/

namespace JumpQuarticCores

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

private theorem prime_power_identity {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p^(k+1)).totient * σ 1 (p^(k+1)) + p^k = (p^(k+1))^2 := by
  have hg := geom_sum_mul_add (p-1) (k+2)
  rw [Nat.sub_add_cancel hp.one_le] at hg
  rw [Nat.totient_prime_pow_succ hp k, sigma_one_apply_prime_pow hp]
  calc
    _ = p^k * ((∑ i ∈ Finset.range (k+2), p^i)*(p-1)+1) := by ring
    _ = p^k * p^(k+2) := by rw [hg]
    _ = (p^(k+1))^2 := by ring

private theorem totient_sigma_bounds (n : ℕ) :
    n.totient * σ 1 n ≤ n^2 ∧ (1<n → n.totient * σ 1 n < n^2) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      have h := prime_power_identity hp k
      have hp0 : 0 < p^k := pow_pos hp.pos k
      exact ⟨by omega, fun _ => by omega⟩
  | coprime a b ha hb hab iha ihb =>
    have hstrict : (a*b).totient * σ 1 (a*b) < (a*b)^2 := by
      calc
        _ = (a.totient * σ 1 a) * (b.totient * σ 1 b) := by
          rw [Nat.totient_mul hab, isMultiplicative_sigma.map_mul_of_coprime hab]
          ring
        _ ≤ (a.totient * σ 1 a) * b^2 := Nat.mul_le_mul_left _ ihb.1
        _ < a^2*b^2 := Nat.mul_lt_mul_of_pos_right (iha.2 ha) (by positivity)
        _ = _ := by ring
    exact ⟨hstrict.le, fun _ => hstrict⟩

theorem totient_mul_sigma_lt_square {n : ℕ} (hn : 1<n) :
    n.totient * σ 1 n < n^2 := (totient_sigma_bounds n).2 hn

private theorem affine_unique
    (a b h A B C D P₁ Q₁ P₂ Q₂ : ℚ)
    (hh : 0<h) (hA : A≤a) (hC : a≤C) (hprod : A*C<a^2)
    (hg₁ : a*P₁+h=b*Q₁) (hg₂ : a*P₂+h=b*Q₂)
    (hf₁ : A*(P₁-1)+h=B*(Q₁-1))
    (hf₂ : A*(P₂-1)+h=B*(Q₂-1))
    (hs₁ : C*(P₁+1)+h=D*(Q₁+1))
    (hs₂ : C*(P₂+1)+h=D*(Q₂+1)) : P₁=P₂ := by
  by_contra hne
  have hd : P₁-P₂≠0 := sub_ne_zero.mpr hne
  have hf : (a*B-b*A)*(P₁-P₂)=0 := by
    linear_combination B*(hg₁-hg₂)-b*(hf₁-hf₂)
  have hs : (a*D-b*C)*(P₁-P₂)=0 := by
    linear_combination D*(hg₁-hg₂)-b*(hs₁-hs₂)
  have hfs : a*B=b*A := sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hd)
  have hss : a*D=b*C := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right hd)
  have hi : h*(a-A)=A*(a-b) := by
    linear_combination a*hf₁-A*hg₁+(Q₁-1)*hfs
  have hj : h*(C-a)=C*(a-b) := by
    linear_combination C*hg₁-a*hs₁-(Q₁+1)*hss
  have he : h*(a*(A+C)-2*A*C)=0 := by
    linear_combination C*hi-A*hj
  have he' : a*(A+C)-2*A*C=0 :=
    (mul_eq_zero.mp he).resolve_left hh.ne'
  have hn := mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hC)
  nlinarith

/-- For a fixed nontrivial left cofactor and any positive shift, the two
simultaneous arithmetic-function jumps determine the prime pair uniquely. -/
theorem fixed_cofactor_unique {a b h P₁ Q₁ P₂ Q₂ : ℕ}
    (ha : 1<a) (hh : 0<h)
    (hP₁ : P₁.Prime) (hQ₁ : Q₁.Prime) (hP₂ : P₂.Prime) (hQ₂ : Q₂.Prime)
    (hcP₁ : a.Coprime P₁) (hcQ₁ : b.Coprime Q₁)
    (hcP₂ : a.Coprime P₂) (hcQ₂ : b.Coprime Q₂)
    (hg₁ : a*P₁+h=b*Q₁) (hg₂ : a*P₂+h=b*Q₂)
    (hf₁ : (a*P₁).totient+h=(b*Q₁).totient)
    (hf₂ : (a*P₂).totient+h=(b*Q₂).totient)
    (hs₁ : σ 1 (a*P₁)+h=σ 1 (b*Q₁))
    (hs₂ : σ 1 (a*P₂)+h=σ 1 (b*Q₂)) :
    P₁=P₂ ∧ Q₁=Q₂ := by
  have hb : 0<b := by
    by_contra! hz
    have : b=0 := by omega
    simp [this] at hg₁
    omega
  have htA := Nat.totient_le a
  have htC : a≤σ 1 a := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (fun d _ => Nat.zero_le d)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)
  have htprod := totient_mul_sigma_lt_square ha
  have phi (r P : ℕ) (hp : P.Prime) (hc : r.Coprime P) :
      ((r*P).totient:ℚ)=(r.totient:ℚ)*((P:ℚ)-1) := by
    rw [Nat.totient_mul hc,Nat.totient_prime hp]
    push_cast [Nat.cast_sub hp.one_le]
    rfl
  have sig (r P : ℕ) (hp : P.Prime) (hc : r.Coprime P) :
      (σ 1 (r*P):ℚ)=(σ 1 r:ℚ)*((P:ℚ)+1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,
      show σ 1 P=P+1 by simpa using sigma_one_apply_prime_pow (i:=1) hp]
    push_cast
    rfl
  have hf₁' := congrArg (fun z:ℕ => (z:ℚ)) hf₁
  have hf₂' := congrArg (fun z:ℕ => (z:ℚ)) hf₂
  have hs₁' := congrArg (fun z:ℕ => (z:ℚ)) hs₁
  have hs₂' := congrArg (fun z:ℕ => (z:ℚ)) hs₂
  push_cast at hf₁' hf₂' hs₁' hs₂'
  rw [phi a P₁ hP₁ hcP₁,phi b Q₁ hQ₁ hcQ₁] at hf₁'
  rw [phi a P₂ hP₂ hcP₂,phi b Q₂ hQ₂ hcQ₂] at hf₂'
  rw [sig a P₁ hP₁ hcP₁,sig b Q₁ hQ₁ hcQ₁] at hs₁'
  rw [sig a P₂ hP₂ hcP₂,sig b Q₂ hQ₂ hcQ₂] at hs₂'
  have hP : (P₁:ℚ)=P₂ := affine_unique a b h a.totient b.totient
    (σ 1 a) (σ 1 b) P₁ Q₁ P₂ Q₂ (by exact_mod_cast hh)
    (by exact_mod_cast htA) (by exact_mod_cast htC) (by exact_mod_cast htprod)
    (by exact_mod_cast hg₁) (by exact_mod_cast hg₂) hf₁' hf₂' hs₁' hs₂'
  have hP' : P₁=P₂ := by exact_mod_cast hP
  refine ⟨hP', ?_⟩
  rw [hP'] at hg₁
  exact Nat.eq_of_mul_eq_mul_left hb (by omega : b*Q₁=b*Q₂)

end JumpQuarticCores
