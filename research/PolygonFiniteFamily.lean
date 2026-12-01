import PolygonObstructionFormal

/-!
Finite rational-isometry obstruction for the exact polygonal descent rank.
Contributed by @marbin2050 with Codex assistance. The imported core is frozen.
-/

namespace PolygonFiniteFamily

open PolygonObstructionFormal

private theorem abs_mod119 {v c : ℤ} (hc : c = 1 ∨ c = -1) (hvc : v * c < 0) :
    (120 * v + c).natAbs % 120 = 119 := by
  rcases hc with rfl | rfl
  · have hn : 120 * v + 1 ≤ 0 := by omega
    have he : ((120 * v + 1).natAbs : ℤ) = -(120 * v + 1) := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by omega : 0 ≤ -(120 * v + 1))]
    omega
  · have hn : 0 ≤ 120 * v + -1 := by omega
    have he := Int.natAbs_of_nonneg hn
    omega

private theorem opposite_sign {d r c : ℤ} (hd : 0 < d)
    (hc : c = 1 ∨ c = -1) (hr : r ≠ 0)
    (he : (r + d * c) ^ 2 ≤ d ^ 2) : r * c < 0 := by
  rcases hc with rfl | rfl
  · simp only [mul_one] at *
    by_contra h
    have hm := mul_nonneg (show 0 ≤ r by omega) hd.le
    have hz : r ^ 2 = 0 := by nlinarith [sq_nonneg r]
    exact hr (sq_eq_zero_iff.mp hz)
  · simp only [mul_neg, mul_one] at *
    by_contra h
    have hm := mul_nonpos_of_nonpos_of_nonneg (show r ≤ 0 by omega) hd.le
    have hz : r ^ 2 = 0 := by nlinarith [sq_nonneg r]
    exact hr (sq_eq_zero_iff.mp hz)

theorem integral_ray (D h : ℕ) (hD : 0 < D) (hh : 0 < h)
    (R A : Fin 3 → ℤ)
    (hA : 15 * A 0 ^ 2 + 5 * A 1 ^ 2 + 3 * A 2 ^ 2 = 23)
    (hE : 15 * (R 0 + D * A 0) ^ 2 + 5 * (R 1 + D * A 1) ^ 2 +
      3 * (R 2 + D * A 2) ^ 2 = 3 * (D : ℤ) ^ 2) :
    let z := fun i => 120 * (h : ℤ) * R i + A i
    let u := 120 * D * h - 1
    (z 0).natAbs % 2 = 0 ∨
    ((z 0).natAbs = u ∧ (z 1).natAbs = u ∧ (z 2).natAbs = 1) ∨
    ((z 0).natAbs % 120 = 119 ∧ (z 1).natAbs % 120 = 119 ∧
      (z 2).natAbs % 120 = 119) := by
  dsimp
  have hd : 0 < (D : ℤ) := by exact_mod_cast hD
  have hh' : 0 < (h : ℤ) := by exact_mod_cast hh
  have hs : 1 ≤ 120 * D * h := by nlinarith
  have hu : ((120 * D * h - 1 : ℕ) : ℤ) = 120 * (D : ℤ) * h - 1 := by
    rw [Nat.cast_sub hs]
    push_cast
    rfl
  have he₀ : (R 0 + D * A 0) ^ 2 < (D : ℤ) ^ 2 := by
    nlinarith only [hE, sq_nonneg (R 1 + D * A 1),
      sq_nonneg (R 2 + D * A 2), sq_pos_of_pos hd]
  have he₁ : (R 1 + D * A 1) ^ 2 < (D : ℤ) ^ 2 := by
    nlinarith only [hE, sq_nonneg (R 0 + D * A 0),
      sq_nonneg (R 2 + D * A 2), sq_pos_of_pos hd]
  have he₂ : (R 2 + D * A 2) ^ 2 ≤ (D : ℤ) ^ 2 := by
    nlinarith only [hE, sq_nonneg (R 0 + D * A 0), sq_nonneg (R 1 + D * A 1)]
  rcases integer_norm23 (A 0) (A 1) (A 2) hA with heven | ⟨ha₀, ha₁, ha₂⟩
  · left
    rw [heven.1, add_zero, Int.natAbs_mul, Int.natAbs_mul]
    norm_num [Nat.mul_mod]
  · have hR₀ : R 0 ≠ 0 := by
      intro hz
      rcases ha₀ with ha₀ | ha₀ <;> simp [hz, ha₀] at he₀
    have hR₁ : R 1 ≠ 0 := by
      intro hz
      rcases ha₁ with ha₁ | ha₁ <;> simp [hz, ha₁] at he₁
    have hbad (i : Fin 3) (hc : A i = 1 ∨ A i = -1) (hr : R i ≠ 0)
        (he : (R i + D * A i) ^ 2 ≤ (D : ℤ) ^ 2) :
        (120 * (h : ℤ) * R i + A i).natAbs % 120 = 119 := by
      rw [mul_assoc (120 : ℤ)]
      apply abs_mod119 hc
      have hsign := opposite_sign hd hc hr he
      simpa only [mul_assoc] using mul_neg_of_pos_of_neg hh' hsign
    right
    by_cases hz : R 2 = 0
    · left
      have hsq : A 2 ^ 2 = 1 := by rcases ha₂ with h | h <;> simp [h]
      have he := hE
      simp only [hz, zero_add, mul_pow, hsq, mul_one] at he
      have hz₀ : R 0 + D * A 0 = 0 := by
        apply sq_eq_zero_iff.mp
        nlinarith [sq_nonneg (R 1 + D * A 1)]
      have hz₁ : R 1 + D * A 1 = 0 := by
        apply sq_eq_zero_iff.mp
        nlinarith [sq_nonneg (R 0 + D * A 0)]
      have hf (r c : ℤ) (hc : c = 1 ∨ c = -1) (he : r + D * c = 0) :
          (120 * (h : ℤ) * r + c).natAbs = 120 * D * h - 1 := by
        have hr : r = -(D : ℤ) * c := by linarith
        have heq : 120 * (h : ℤ) * r + c = -((120 * D * h - 1 : ℕ) : ℤ) * c := by
          rw [hr, hu]
          ring
        rw [heq, Int.natAbs_mul]
        rcases hc with rfl | rfl <;> simp
      exact ⟨hf _ _ ha₀ hz₀, hf _ _ ha₁ hz₁, by
        rcases ha₂ with ha₂ | ha₂ <;> simp [hz, ha₂]⟩
    · exact Or.inr ⟨hbad 0 ha₀ hR₀ he₀.le, hbad 1 ha₁ hR₁ he₁.le,
        hbad 2 ha₂ hz he₂⟩

def qQ (v : Fin 3 → ℚ) : ℚ := 15 * v 0 ^ 2 + 5 * v 1 ^ 2 + 3 * v 2 ^ 2

private theorem rat_clear (x : ℚ) (D : ℕ) (hd : x.den ∣ D) :
    ∃ r : ℤ, (r : ℚ) = D * x := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨(k : ℤ) * x.num, ?_⟩
  have hnum : x * (x.den : ℚ) = x.num :=
    (eq_div_iff (by exact_mod_cast x.den_pos.ne' : (x.den : ℚ) ≠ 0)).mp x.num_div_den.symm
  push_cast
  rw [hk, Nat.cast_mul, ← hnum]
  ring

theorem finite_denominator (F : Finset ((Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))) :
    ∃ D : ℕ, 0 < D ∧ ∀ U ∈ F, ∃ R : Fin 3 → ℤ,
      ∀ i, (R i : ℚ) = D * U ![1, 1, 0] i := by
  classical
  let D := ∏ U ∈ F, ∏ i : Fin 3, (U ![1, 1, 0] i).den
  refine ⟨D, ?_, ?_⟩
  · exact Finset.prod_pos fun U _ => Finset.prod_pos fun i _ => (U ![1, 1, 0] i).den_pos
  · intro U hU
    have hc (i : Fin 3) : ∃ r : ℤ, (r : ℚ) = D * U ![1, 1, 0] i := by
      apply rat_clear
      have hsmall : (U ![1, 1, 0] i).den ∣ ∏ j : Fin 3, (U ![1, 1, 0] j).den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hbig : (∏ j : Fin 3, (U ![1, 1, 0] j).den) ∣ D := by
        exact Finset.dvd_prod_of_mem (fun V => ∏ j : Fin 3, (V ![1, 1, 0] j).den) hU
      exact hsmall.trans hbig
    choose R hR using hc
    exact ⟨R, hR⟩

private theorem rank_no_drop {n u x y z : ℕ}
    (hu : u % 120 = 119)
    (hQ : 15 * u ^ 2 + 5 * u ^ 2 + 3 = 120 * n + 23)
    (hs : 7 ≤ score x y z) : ¬ rank n x y z < rank n u u 1 := by
  have hstart := diagonal_score (u := u) (by omega)
  have hpow := Nat.le_self_pow (by decide : 2 ≠ 0) u
  have hsum : u + u + 1 < 3 * (120 * n + 23) + 1 := by omega
  have hm := Nat.mul_le_mul_right (3 * (120 * n + 23) + 1) hs
  unfold rank
  rw [hstart]
  omega

theorem one_isometry (D h n : ℕ) (hD : 0 < D) (hh : 0 < h)
    (U : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))
    (hU : ∀ v, qQ (U v) = qQ v) (R : Fin 3 → ℤ)
    (hR : ∀ i, (R i : ℚ) = D * U ![1, 1, 0] i)
    (w : Fin 3 → ℤ)
    (hw : U ![(120 * D * h - 1 : ℕ), (120 * D * h - 1 : ℕ), 1] =
      fun i => (w i : ℚ))
    (hn : 15 * (120 * D * h - 1) ^ 2 + 5 * (120 * D * h - 1) ^ 2 + 3 =
      120 * n + 23) :
    ¬ rank n (w 0).natAbs (w 1).natAbs (w 2).natAbs <
      rank n (120 * D * h - 1) (120 * D * h - 1) 1 := by
  let s := 120 * D * h
  let A : Fin 3 → ℤ := fun i => w i - 120 * (h : ℤ) * R i
  have hs : 1 ≤ s := by dsimp [s]; nlinarith
  have hus : ((s - 1 : ℕ) : ℚ) + 1 = s := by
    rw [Nat.cast_sub hs]
    push_cast
    ring
  have hv : (![(s - 1 : ℕ), (s - 1 : ℕ), 1] : Fin 3 → ℚ) =
      (s : ℚ) • ![1, 1, 0] + ![-1, -1, 1] := by
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two] <;> linarith
  have hlin := congrArg U hv
  rw [map_add, map_smul, hw] at hlin
  have hAcast (i : Fin 3) : (A i : ℚ) = U ![-1, -1, 1] i := by
    have hi := congrFun hlin i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    change (w i : ℚ) = (s : ℚ) * U ![1, 1, 0] i + U ![-1, -1, 1] i at hi
    change ((w i - 120 * (h : ℤ) * R i : ℤ) : ℚ) = _
    push_cast
    rw [hR, hi]
    dsimp [s]
    push_cast
    ring
  have hA : 15 * A 0 ^ 2 + 5 * A 1 ^ 2 + 3 * A 2 ^ 2 = 23 := by
    have h := hU ![-1, -1, 1]
    norm_num [qQ, Matrix.cons_val_two, ← hAcast] at h
    exact_mod_cast h
  have hE : 15 * (R 0 + D * A 0) ^ 2 + 5 * (R 1 + D * A 1) ^ 2 +
      3 * (R 2 + D * A 2) ^ 2 = 3 * (D : ℤ) ^ 2 := by
    have hsum : (![1, 1, 0] : Fin 3 → ℚ) + ![-1, -1, 1] = ![0, 0, 1] := by
      ext i
      fin_cases i <;> norm_num
    have h := hU ((![1, 1, 0] : Fin 3 → ℚ) + ![-1, -1, 1])
    rw [map_add, hsum] at h
    norm_num [qQ, Matrix.cons_val_two] at h
    have he :
        15 * ((R 0 : ℚ) + D * A 0) ^ 2 + 5 * ((R 1 : ℚ) + D * A 1) ^ 2 +
          3 * ((R 2 : ℚ) + D * A 2) ^ 2 = 3 * (D : ℚ) ^ 2 := by
      simp only [hR, hAcast]
      linear_combination (D : ℚ) ^ 2 * h
    exact_mod_cast he
  have ht := integral_ray D h hD hh R A hA hE
  dsimp at ht
  have ha (i : Fin 3) : 120 * (h : ℤ) * R i + A i = w i := by dsimp [A]; ring
  simp only [ha] at ht
  have hu : (120 * D * h - 1) % 120 = 119 := by
    have : 0 < D * h := Nat.mul_pos hD hh
    rw [Nat.mul_assoc 120 D h]
    omega
  rcases ht with heven | hfixed | hbad
  · apply rank_no_drop hu hn
    have he := even_score (y := (w 1).natAbs) (z := (w 2).natAbs) heven
    omega
  · rw [hfixed.1, hfixed.2.1, hfixed.2.2]
    exact lt_irrefl _
  · exact rank_no_drop hu hn (by
      have := negative_score hbad.1 hbad.2.1 hbad.2.2
      omega)

theorem diagonal_index (u : ℕ) (hu : u % 120 = 119) :
    15 * u ^ 2 + 5 * u ^ 2 + 3 = 120 * ((u ^ 2 - 1) / 6) + 23 := by
  have hu₆ : u % 6 = 5 := by omega
  have hsq : u ^ 2 % 6 = 1 := by norm_num [Nat.pow_mod, hu₆]
  omega

theorem finite_family
    (F : Finset ((Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)))
    (hF : ∀ U ∈ F, ∀ v, qQ (U v) = qQ v) :
    ∃ D : ℕ, 0 < D ∧ ∀ h : ℕ, 0 < h →
      let u := 120 * D * h - 1
      let n := (u ^ 2 - 1) / 6
      ∀ U ∈ F, ∀ w : Fin 3 → ℤ,
        U ![(u : ℚ), (u : ℚ), 1] = (fun i => (w i : ℚ)) →
        ¬ rank n (w 0).natAbs (w 1).natAbs (w 2).natAbs < rank n u u 1 := by
  obtain ⟨D, hD, hclear⟩ := finite_denominator F
  refine ⟨D, hD, ?_⟩
  intro h hh
  dsimp only
  intro U hU w hw
  obtain ⟨R, hR⟩ := hclear U hU
  apply one_isometry D h _ hD hh U (hF U hU) R hR w hw
  apply diagonal_index
  have : 0 < D * h := Nat.mul_pos hD hh
  rw [Nat.mul_assoc 120 D h]
  omega

theorem cofinal_leaf_obstruction
    (F : Finset ((Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)))
    (hF : ∀ U ∈ F, ∀ v, qQ (U v) = qQ v) (B : ℕ) :
    ∃ n u : ℕ, B < n ∧ u % 120 = 119 ∧
      15 * u ^ 2 + 5 * u ^ 2 + 3 = 120 * n + 23 ∧
      u.gcd (u.gcd 1) = 1 ∧
      (u % 2 = 1 ∧ u % 2 = 1 ∧ (1 : ℕ) % 2 = 1) ∧
      (1 : ℕ) % 10 = 1 ∧ u % 6 ≠ 1 ∧
      ¬ (u % 6 = 5 ∧ (u % 4 ≠ u % 4 ∨ 3 * u < u)) ∧
      ∀ U ∈ F, ∀ w : Fin 3 → ℤ,
        U ![(u : ℚ), (u : ℚ), 1] = (fun i => (w i : ℚ)) →
        ¬ rank n (w 0).natAbs (w 1).natAbs (w 2).natAbs < rank n u u 1 := by
  obtain ⟨D, hD, hfamily⟩ := finite_family F hF
  let u := 120 * D * (B + 1) - 1
  let n := (u ^ 2 - 1) / 6
  have hu : u % 120 = 119 := by
    have : 0 < D * (B + 1) := Nat.mul_pos hD (by omega)
    dsimp [u]
    rw [Nat.mul_assoc 120 D (B + 1)]
    omega
  have hn : 15 * u ^ 2 + 5 * u ^ 2 + 3 = 120 * n + 23 := diagonal_index u hu
  have humin : 120 * (B + 1) - 1 ≤ u := by
    exact Nat.sub_le_sub_right
      (Nat.mul_le_mul_right (B + 1) (by omega : 120 ≤ 120 * D)) 1
  have hlarge : B < n := by
    have hp := Nat.le_self_pow (by decide : 2 ≠ 0) u
    omega
  refine ⟨n, u, hlarge, hu, hn, by simp, ?_, by decide, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · exact hfamily (B + 1) (by omega)

private theorem zero_score_drop {n u x y : ℕ}
    (hq : 15 * x ^ 2 + 5 * y ^ 2 + 3 = 120 * n + 23)
    (hscore : score x y 1 = 0) (hstart : score u u 1 = 6) :
    rank n x y 1 < rank n u u 1 := by
  have hx := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have hy := Nat.le_self_pow (by decide : 2 ≠ 0) y
  have hsum : x + y + 1 < 3 * (120 * n + 23) + 1 := by omega
  unfold rank
  rw [hscore, hstart]
  omega

private theorem large_index {B n u h : ℕ}
    (hn : 15 * u ^ 2 + 5 * u ^ 2 + 3 = 120 * n + 23)
    (hhu : h ≤ u) (hlow : 120 * (B + 1) ≤ h) : B < n := by
  have hp := Nat.le_self_pow (by decide : 2 ≠ 0) u
  omega

theorem cofinal_soluble_obstruction
    (F : Finset ((Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)))
    (hF : ∀ U ∈ F, ∀ v, qQ (U v) = qQ v) (B : ℕ) :
    ∃ n u x y : ℕ, B < n ∧ u % 120 = 119 ∧
      15 * u ^ 2 + 5 * u ^ 2 + 3 = 120 * n + 23 ∧
      15 * x ^ 2 + 5 * y ^ 2 + 3 = 120 * n + 23 ∧
      x.gcd (y.gcd 1) = 1 ∧ x % 2 = 1 ∧ y % 6 = 1 ∧ score x y 1 = 0 ∧
      rank n x y 1 < rank n u u 1 ∧
      ∀ U ∈ F, ∀ w : Fin 3 → ℤ,
        U ![(u : ℚ), (u : ℚ), 1] = (fun i => (w i : ℚ)) →
        ¬ rank n (w 0).natAbs (w 1).natAbs (w 2).natAbs < rank n u u 1 := by
  obtain ⟨D, hD, hfamily⟩ := finite_family F hF
  cases D with
  | zero => omega
  | succ d =>
    let t := B + 1
    let q := 43200 * d ^ 2 + 86400 * d + 43201
    let h := 120 * (d + 1) * t + 120 * d + 119
    let H := q * t + 43200 * d ^ 2 + 86040 * d + 42841
    let u := q * h
    let x := h * (43200 * d ^ 2 + 86640 * d + 43439)
    let y := h * (43200 * d ^ 2 + 85680 * d + 42479)
    let n := (u ^ 2 - 1) / 6
    have hheight : 120 * (d + 1) * H = u + 1 := by dsimp [H, u, q, h]; ring
    have huheight : 120 * (d + 1) * H - 1 = u := by omega
    have hH : 0 < H := by dsimp [H]; omega
    have hhm : h % 120 = 119 := by
      clear * - d t h
      dsimp [h]
      rw [Nat.mul_assoc 120 (d + 1) t]
      omega
    have hu : u % 120 = 119 := by
      have hqm : q % 120 = 1 := by clear * - d q; dsimp [q]; omega
      dsimp only [u]
      rw [Nat.mul_mod, hqm, hhm]
    have hn : 15 * u ^ 2 + 5 * u ^ 2 + 3 = 120 * n + 23 := diagonal_index u hu
    have hnorm : 15 * x ^ 2 + 5 * y ^ 2 + 3 = 15 * u ^ 2 + 5 * u ^ 2 + 3 := by
      dsimp [x, y, u, q, h]
      ring
    have hq : 15 * x ^ 2 + 5 * y ^ 2 + 3 = 120 * n + 23 := hnorm.trans hn
    have hx₂ : x % 2 = 1 := by
      have hh₂ : h % 2 = 1 := by clear * - hhm; omega
      have hp : (43200 * d ^ 2 + 86640 * d + 43439) % 2 = 1 := by clear * - d; omega
      dsimp only [x]
      rw [Nat.mul_mod, hh₂, hp]
    have hy₆ : y % 6 = 1 := by
      have hh₆ : h % 6 = 5 := by clear * - hhm; omega
      have hp : (43200 * d ^ 2 + 85680 * d + 42479) % 6 = 5 := by clear * - d; omega
      dsimp only [y]
      rw [Nat.mul_mod, hh₆, hp]
    have hy₂ : y % 2 = 1 := by clear * - hy₆; omega
    have hscore : score x y 1 = 0 := by simp [score, hx₂, hy₂, hy₆]
    have hu₆ : u % 6 = 5 := by clear * - hu; omega
    have hstart : score u u 1 = 6 := diagonal_score hu₆
    have hdrop : rank n x y 1 < rank n u u 1 := zero_score_drop hq hscore hstart
    have hhu : h ≤ u := by
      exact Nat.le_mul_of_pos_left h (by clear * - d q; dsimp [q]; omega)
    have hlow : 120 * (B + 1) ≤ h := by
      have hm := Nat.mul_le_mul_right t (by omega : 120 ≤ 120 * (d + 1))
      clear * - hm
      dsimp [h, t] at *
      omega
    have hlarge : B < n := large_index hn hhu hlow
    refine ⟨n, u, x, y, hlarge, hu, hn, hq, by simp, hx₂, hy₆, hscore, hdrop, ?_⟩
    have hno := hfamily H hH
    dsimp only at hno
    rw [huheight] at hno
    exact hno


end PolygonFiniteFamily
