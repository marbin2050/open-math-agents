import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1

/-!
Reduction of the remaining good-third-coordinate descent in A287616.
Credit: @marbin2050. The u<v one-move repair was already identified in
PR #104381; the uncovered diagonal branch was noted by @yhay81 (#126074)
and @i-kacba (#621050). The diagonal construction uses classical binary
norm composition, independently of bounded searches in the three moves
of Cao, Guo, Qiu, Feng and Gao (arXiv:2606.26035v1).

The residuals are v<u and the diagonal lacking a positive even A and odd B
with u^2=B^2+3*A^2. The classical characterization by inert prime factors is
explained in the companion manuscript, not assumed as a Lean theorem.
-/

namespace OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R2

lemma abs_odd {a : ℤ} (h : a % 2 = 1) : a.natAbs % 2 = 1 := by
  by_cases hn : 0 ≤ a
  · have e := Int.natAbs_of_nonneg hn
    omega
  · have e : (a.natAbs : ℤ) = -a := by
      rw [← Int.natAbs_neg a, Int.natAbs_of_nonneg (by omega : 0 ≤ -a)]
    omega

lemma abs_sq (a : ℤ) : (a.natAbs : ℤ) ^ 2 = a ^ 2 := by
  simp [pow_two]

lemma binary_primitive {u w x y : ℕ}
    (hn : 3 * x ^ 2 + y ^ 2 = 4 * u ^ 2)
    (hx : x % 2 = 1) (hp : u.gcd (u.gcd w) = 1) : x.gcd (y.gcd w) = 1 := by
  by_contra hne
  obtain ⟨p, prime, hd⟩ := Nat.exists_prime_and_dvd hne
  have dx := hd.trans (Nat.gcd_dvd_left x (y.gcd w))
  have dyw := hd.trans (Nat.gcd_dvd_right x (y.gcd w))
  have dy := dyw.trans (Nat.gcd_dvd_left y w)
  have dw := dyw.trans (Nat.gcd_dvd_right y w)
  have p2 : p ≠ 2 := by intro h; subst p; omega
  have h4 : ¬ p ∣ 4 := by
    intro h
    have h2 := prime.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by norm_num at h ⊢; exact h)
    exact p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h2)
  have dn : p ∣ 4 * u ^ 2 := by
    rw [← hn]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow dx (by decide)) _) (dvd_pow dy (by decide))
  have du := prime.dvd_of_dvd_pow ((prime.dvd_mul.mp dn).resolve_left h4)
  have hg := Nat.dvd_gcd du (Nat.dvd_gcd du dw)
  exact prime.not_dvd_one (hp ▸ hg)

/-- A norm composition either repairs the middle residue or shortens the pair. -/
lemma binary_candidate {u A B : ℕ} (hA : 0 < A) (hAe : A % 2 = 0)
    (hBo : B % 2 = 1) (hu : u % 3 = 2) (hn : u ^ 2 = B ^ 2 + 3 * A ^ 2) :
    ∃ x y : ℕ, 3 * x ^ 2 + y ^ 2 = 4 * u ^ 2 ∧
      x % 2 = 1 ∧ y % 2 = 1 ∧ (y % 6 = 1 ∨ x + y < 2 * u) := by
  have hB3 : B % 3 = 1 ∨ B % 3 = 2 := by
    have hum : u ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hu]
    have hm : B ^ 2 % 3 = 1 := by omega
    rw [Nat.pow_mod] at hm
    have hb := Nat.mod_lt B (by decide : 0 < 3)
    interval_cases h : B % 3
    · norm_num at hm
    · exact Or.inl rfl
    · exact Or.inr rfl
  have normZ : (u : ℤ) ^ 2 = (B : ℤ) ^ 2 + 3 * (A : ℤ) ^ 2 := by exact_mod_cast hn
  by_cases hlt : B < 3 * A
  · rcases hB3 with hb | hb
    · refine ⟨((A : ℤ) - B).natAbs, 3 * A + B, ?_, ?_, ?_, Or.inl ?_⟩
      · have : 3 * (((A : ℤ) - B).natAbs : ℤ) ^ 2 + (3 * (A : ℤ) + B) ^ 2 =
            4 * (u : ℤ) ^ 2 := by rw [abs_sq]; nlinarith [normZ]
        exact_mod_cast this
      · exact abs_odd (by omega)
      · omega
      · omega
    · refine ⟨A + B, 3 * A - B, ?_, ?_, ?_, Or.inl ?_⟩
      · have hy : 3 * A - B + B = 3 * A := by omega
        nlinarith [hn]
      · omega
      · omega
      · omega
  · refine ⟨A + B, B - 3 * A, ?_, ?_, ?_, ?_⟩
    · have hy : B - 3 * A + 3 * A = B := by omega
      nlinarith [hn]
    · omega
    · omega
    · rcases hB3 with hb | hb
      · exact Or.inl (by omega)
      · right
        have hBu : B < u := by nlinarith [pow_pos hA 2]
        omega

/-- The known u<v repair, proved here directly from its two integer equations. -/
lemma uv_candidate {u v w : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (hm : u % 4 = v % 4) (hlt : u < v) (hle : v ≤ 3 * u)
    (hp : u.gcd (v.gcd w) = 1) :
    ∃ x y : ℕ, 3 * x ^ 2 + y ^ 2 = 3 * u ^ 2 + v ^ 2 ∧
      x.gcd (y.gcd w) = 1 ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ x + y < u + v := by
  let x := (u + v) / 2
  let y := (3 * u - v) / 2
  have hx : 2 * x = u + v := by dsimp [x]; omega
  have hy : 2 * y + v = 3 * u := by dsimp [y]; omega
  have hx₂ : x % 2 = 1 := by omega
  have hy₂ : y % 2 = 1 := by omega
  have prim : x.gcd (y.gcd w) = 1 := by
    by_contra hne
    obtain ⟨p, prime, hd⟩ := Nat.exists_prime_and_dvd hne
    have dx := hd.trans (Nat.gcd_dvd_left x (y.gcd w))
    have dyw := hd.trans (Nat.gcd_dvd_right x (y.gcd w))
    have dy := dyw.trans (Nat.gcd_dvd_left y w)
    have dw := dyw.trans (Nat.gcd_dvd_right y w)
    have p2 : ¬ p ∣ 2 := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h
      subst p
      omega
    have du : p ∣ u := by
      have ht : x + y = 2 * u := by omega
      have hd : p ∣ 2 * u := ht ▸ dvd_add dx dy
      exact (prime.dvd_mul.mp hd).resolve_left p2
    have dv : p ∣ v := by
      have h : p ∣ 2 * x - u := Nat.dvd_sub (dvd_mul_of_dvd_right dx 2) du
      have he : 2 * x - u = v := by omega
      rwa [he] at h
    have hg := Nat.dvd_gcd du (Nat.dvd_gcd dv dw)
    exact prime.not_dvd_one (hp ▸ hg)
  refine ⟨x, y, ?_, prim, hx₂, hy₂, ?_⟩
  · nlinarith [sq_nonneg (u + v), sq_nonneg (3 * u - v)]
  · omega

lemma rank_decrease {n u v w x y : ℕ}
    (hq : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hu : u % 2 = 1) (hv : v % 2 = 1) (hw : w % 10 = 1)
    (hv₆ : v % 6 = 5) (hm : u % 4 = v % 4)
    (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hn : 3 * x ^ 2 + y ^ 2 = 3 * u ^ 2 + v ^ 2)
    (hbetter : y % 6 = 1 ∨ x + y < u + v) :
    let R := fun x y z : ℕ ↦
      let odd := x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1
      let bv := if odd ∧ y % 6 = 1 then 0 else 1
      let bw := if odd ∧ z % 10 = 1 then 0 else 1
      (5 * (bv + bw) + (if odd ∧ x % 4 ≠ y % 4 then 0 else bv) +
        (if (x + z) % 3 = 0 then 0 else bw) + (if odd then 0 else 2)) *
        (3 * (120 * n + 23) + 1) + x + y + z
    R x y w < R u v w := by
  have hw₂ : w % 2 = 1 := by omega
  have heq : 15 * x ^ 2 + 5 * y ^ 2 + 3 * w ^ 2 = 120 * n + 23 := by
    nlinarith [hq, hn]
  have hsum : x + y + w < 3 * (120 * n + 23) + 1 := by
    have hxx := Nat.le_self_pow (by decide : 2 ≠ 0) x
    have hyy := Nat.le_self_pow (by decide : 2 ≠ 0) y
    have hww := Nat.le_self_pow (by decide : 2 ≠ 0) w
    omega
  dsimp only
  simp only [hu, hv, hw₂, hw, hx, hy, hv₆, hm, true_and, and_true,
    and_false, if_true, if_false, Nat.reduceEqDiff, Nat.reduceMul, Nat.add_zero]
  rcases hbetter with good | shorter
  · simp only [good, if_true, Nat.reduceMul, Nat.zero_add]
    split_ifs <;> omega
  · split_ifs <;> omega

/-- The strict off-diagonal part left after the one-move repair of u < v. -/
def H1 : Prop :=
  ∀ n u v w : ℕ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23 →
    u.gcd (v.gcd w) = 1 → u % 2 = 1 → v % 2 = 1 → w % 10 = 1 →
    v % 6 = 5 → u % 4 = v % 4 → v < u →
    let R := fun x y z : ℕ ↦
      let odd := x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1
      let bv := if odd ∧ y % 6 = 1 then 0 else 1
      let bw := if odd ∧ z % 10 = 1 then 0 else 1
      (5 * (bv + bw) + (if odd ∧ x % 4 ≠ y % 4 then 0 else bv) +
        (if (x + z) % 3 = 0 then 0 else bw) + (if odd then 0 else 2)) *
        (3 * (120 * n + 23) + 1) + x + y + z
    ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧ R x y z < R u v w

/-- The diagonal with no positive even A and odd B in its exact binary norm equation.
Classically these are exactly the diagonals with only inert prime factors. -/
def H2 : Prop :=
  ∀ n u w : ℕ, 20 * u ^ 2 + 3 * w ^ 2 = 120 * n + 23 →
    u.gcd (u.gcd w) = 1 → u % 6 = 5 → w % 10 = 1 →
    (¬ ∃ A B : ℕ, 0 < A ∧ A % 2 = 0 ∧ B % 2 = 1 ∧
      u ^ 2 = B ^ 2 + 3 * A ^ 2) →
    let R := fun x y z : ℕ ↦
      let odd := x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1
      let bv := if odd ∧ y % 6 = 1 then 0 else 1
      let bw := if odd ∧ z % 10 = 1 then 0 else 1
      (5 * (bv + bw) + (if odd ∧ x % 4 ≠ y % 4 then 0 else bv) +
        (if (x + z) % 3 = 0 then 0 else bw) + (if odd then 0 else 2)) *
        (3 * (120 * n + 23) + 1) + x + y + z
    ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧ R x y z < R u u w

theorem main : H1 → H2 → OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro strict diagonal
  unfold OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1.H1
  intro n u v w hq hp ho hw hvbad hrest
  change u % 2 = 1 ∧ v % 2 = 1 ∧ w % 2 = 1 at ho
  obtain ⟨hu, hv, _⟩ := ho
  have hv₃ : v % 3 ≠ 0 := by
    have h : (5 * v ^ 2) % 3 = 2 := by omega
    rw [Nat.mul_mod, Nat.pow_mod] at h
    intro he
    norm_num [he] at h
  have hv₆ : v % 6 = 5 := by omega
  have hm : u % 4 = v % 4 := by omega
  have hle : v ≤ 3 * u := by omega
  by_cases hlt : v < u
  · exact strict n u v w hq hp hu hv hw hv₆ hm hlt
  by_cases hgt : u < v
  · obtain ⟨x, y, hn, prim, hx, hy, shorter⟩ := uv_candidate hu hv hm hgt hle hp
    refine ⟨x, y, w, ?_, prim, ?_⟩
    · nlinarith [hq, hn]
    · exact rank_decrease hq hu hv hw hv₆ hm hx hy hn (Or.inr shorter)
  have heq : v = u := by omega
  subst v
  by_cases hex : ∃ A B : ℕ, 0 < A ∧ A % 2 = 0 ∧ B % 2 = 1 ∧
      u ^ 2 = B ^ 2 + 3 * A ^ 2
  · obtain ⟨A, B, hA, hAe, hBo, hnorm⟩ := hex
    obtain ⟨x, y, hn, hx, hy, better⟩ := binary_candidate hA hAe hBo
      (by omega : u % 3 = 2) hnorm
    have prim := binary_primitive hn hx hp
    refine ⟨x, y, w, ?_, prim, ?_⟩
    · nlinarith [hq, hn]
    · apply rank_decrease hq hu hu hw hv₆ rfl hx hy
      · nlinarith [hn]
      · rcases better with good | shorter
        · exact Or.inl good
        · exact Or.inr (by omega)
  · exact diagonal n u w (by nlinarith [hq]) hp hv₆ hw hex

end OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R2
