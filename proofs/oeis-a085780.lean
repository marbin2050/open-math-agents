import OMAStatements.S_oeis_a085780

/-!
# OEIS A085780: distinct products of two triangular numbers

A proof of the registered constant-factor growth statement. The zero-inclusive
count and triangular numbers are reused from the statement without redefining them.
The lower bound uses disjoint dyadic rectangles and an explicit collision estimate.
The unordered-pair upper observation was previously recorded in desk note #462911:
https://lefttosolve.com/api/desk/board?problem=oeis-a085780&since=462910
Source conjecture (Charles R. Greathouse IV): https://oeis.org/A085780
Statement prerequisite: https://github.com/lefttosolve2/open-math-agents/pull/120380

This file proves order bounds, not the sharper leading-constant asymptotic in the
separate mathematical note.
-/

-- Credit: @marbin2050

open OMA.S_oeis_a085780 (triangular count)

/-!
Uniform dyadic-shell spacing for the positive conic arising from triangular-product
collisions. The counting map is an integer floor of a scaled rational slope;
its injectivity is proved explicitly, so pairs are never counted twice.
-/

-- Credit: @marbin2050

namespace TriangularProductSpacing

/-- Equal floor indices at a sufficiently fine scale force equal rational slopes. -/
theorem floor_index_cross_eq {D u v x y : ℕ}
    (hv : 0 < v) (hy : 0 < y) (hD : v * y ≤ D)
    (hf : ⌊(D : ℝ) * u / v⌋ = ⌊(D : ℝ) * x / y⌋) : u * y = x * v := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hDR : (v : ℝ) * y ≤ D := by exact_mod_cast hD
  let z : ℤ := ⌊(D : ℝ) * u / v⌋
  have h₁ : (z : ℝ) * v ≤ (D : ℝ) * u :=
    (le_div_iff₀ hvR).mp (Int.floor_le _)
  have h₂ : (D : ℝ) * u < ((z : ℝ) + 1) * v :=
    (div_lt_iff₀ hvR).mp (Int.lt_floor_add_one _)
  have hz : z = ⌊(D : ℝ) * x / y⌋ := hf
  have h₃ : (z : ℝ) * y ≤ (D : ℝ) * x := by
    rw [hz]
    exact (le_div_iff₀ hyR).mp (Int.floor_le _)
  have h₄ : (D : ℝ) * x < ((z : ℝ) + 1) * y := by
    rw [hz]
    exact (div_lt_iff₀ hyR).mp (Int.lt_floor_add_one _)
  have hc₁ := mul_lt_mul_of_pos_right h₂ hyR
  have hc₂ := mul_le_mul_of_nonneg_right h₃ hvR.le
  have hc₃ := mul_lt_mul_of_pos_right h₄ hvR
  have hc₄ := mul_le_mul_of_nonneg_right h₁ hyR.le
  by_contra he
  rcases lt_or_gt_of_ne he with h | h
  · have hh : (u : ℝ) * y + 1 ≤ (x : ℝ) * v := by exact_mod_cast (show u * y + 1 ≤ x * v by omega)
    have hm := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ D by positivity)
    nlinarith
  · have hh : (x : ℝ) * v + 1 ≤ (u : ℝ) * y := by exact_mod_cast (show x * v + 1 ≤ u * y by omega)
    have hm := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ D by positivity)
    nlinarith

/-- On this conic, equal positive slopes imply equal points. -/
theorem conic_slope_injective {A B u v x y : ℕ}
    (hAB : A < B) (hv : 0 < v) (hy : 0 < y)
    (hu : A * u ^ 2 + B = B * v ^ 2 + A)
    (hx : A * x ^ 2 + B = B * y ^ 2 + A)
    (hc : u * y = x * v) : (u, v) = (x, y) := by
  have huZ : (A : ℤ) * u ^ 2 + B = B * v ^ 2 + A := by exact_mod_cast hu
  have hxZ : (A : ℤ) * x ^ 2 + B = B * y ^ 2 + A := by exact_mod_cast hx
  have hcZ : (u : ℤ) * y = (x : ℤ) * v := by exact_mod_cast hc
  have hd : ((B : ℤ) - A) * ((v : ℤ) ^ 2 - (y : ℤ) ^ 2) = 0 := by
    have h₁ := congrArg (fun t : ℤ => t * (y : ℤ) ^ 2) huZ
    have h₂ := congrArg (fun t : ℤ => t * (v : ℤ) ^ 2) hxZ
    have h₃ := congrArg (fun t : ℤ => (A : ℤ) * t ^ 2) hcZ
    nlinarith
  have hne : (B : ℤ) - A ≠ 0 := by
    have hh : (A : ℤ) < B := by exact_mod_cast hAB
    omega
  have hvyZ : (v : ℤ) ^ 2 = (y : ℤ) ^ 2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hne)
  have hvy : v = y := Nat.pow_left_injective (by decide : 2 ≠ 0) (by exact_mod_cast hvyZ)
  subst y
  have hux : u = x := Nat.eq_of_mul_eq_mul_right hv hc
  exact Prod.ext hux rfl

/-- All conic slopes lie in a common interval of scaled length at most 4K. -/
theorem scaled_slope_band {a b k Y u v : ℝ}
    (ha : 0 < a) (hab : a < b) (hk : 0 ≤ k) (hbk : b ≤ k ^ 2 * a)
    (hY : 0 < Y) (hYv : Y ≤ v) (hu : 0 ≤ u)
    (he : a * u ^ 2 + b = b * v ^ 2 + a) :
    4 * Y ^ 2 * Real.sqrt (b / a) - 4 * k ≤ 4 * Y ^ 2 * u / v ∧
      4 * Y ^ 2 * u / v ≤ 4 * Y ^ 2 * Real.sqrt (b / a) := by
  have hv : 0 < v := lt_of_lt_of_le hY hYv
  have hq : 1 < b / a := (lt_div_iff₀ ha).2 (by linarith)
  have hq0 : 0 ≤ b / a := by linarith
  have hs : 0 ≤ u / v := div_nonneg hu hv.le
  have hid : (b / a - (u / v) ^ 2) * v ^ 2 = b / a - 1 := by
    field_simp
    nlinarith
  have hdiff : b / a - (u / v) ^ 2 = (b / a - 1) / v ^ 2 :=
    (eq_div_iff (pow_ne_zero _ hv.ne')).2 hid
  have hdef : 0 ≤ b / a - (u / v) ^ 2 := by rw [hdiff]; positivity
  have hsq := Real.sq_sqrt hq0
  have hroot := Real.sqrt_nonneg (b / a)
  have hrootpos : 0 < Real.sqrt (b / a) := Real.sqrt_pos.2 (by linarith)
  have hsu : u / v ≤ Real.sqrt (b / a) := by nlinarith
  have hYsq : Y ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hY.le hYv 2
  have hprod := mul_le_mul_of_nonneg_right hYsq hdef
  have hdefY : Y ^ 2 * (b / a - (u / v) ^ 2) ≤ b / a := by nlinarith [hid]
  have hcomp : Real.sqrt (b / a) * (Real.sqrt (b / a) - u / v) ≤
      b / a - (u / v) ^ 2 := by
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hsu)]
  have hscaled := mul_le_mul_of_nonneg_left hcomp (sq_nonneg Y)
  have hmul : Real.sqrt (b / a) * (Y ^ 2 * (Real.sqrt (b / a) - u / v)) ≤
      Real.sqrt (b / a) * Real.sqrt (b / a) := by nlinarith
  have hsmall : Y ^ 2 * (Real.sqrt (b / a) - u / v) ≤ Real.sqrt (b / a) :=
    le_of_mul_le_mul_left hmul hrootpos
  have hqk : b / a ≤ k ^ 2 := (div_le_iff₀ ha).2 hbk
  have hrootk : Real.sqrt (b / a) ≤ k := Real.sqrt_le_iff.mpr ⟨hk, hqk⟩
  constructor
  · rw [mul_div_assoc]
    nlinarith only [hsmall, hrootk]
  · simpa only [mul_div_assoc] using
      mul_le_mul_of_nonneg_left hsu (by positivity : 0 ≤ 4 * Y ^ 2)

/-- Uniform finite shell estimate, with explicit control of multiplicities. -/
theorem dyadic_shell_card_bound (S : Finset (ℕ × ℕ)) (A B K Y : ℕ)
    (hA : 0 < A) (hAB : A < B) (hBK : B ≤ K ^ 2 * A)
    (hS : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧
      A * p.1 ^ 2 + B = B * p.2 ^ 2 + A ∧ Y ≤ p.2 ∧ p.2 < 2 * Y) :
    S.card ≤ 4 * K + 1 := by
  classical
  by_cases hY : Y = 0
  · have hnil : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have := hS p hp
      omega
    simp [hnil]
  have hYp : 0 < Y := by omega
  let D : ℕ := 4 * Y ^ 2
  let f : ℕ × ℕ → ℤ := fun p => ⌊(D : ℝ) * p.1 / p.2⌋
  let z : ℤ := ⌊(D : ℝ) * Real.sqrt ((B : ℝ) / A)⌋
  have hinj : Set.InjOn f (S : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    obtain ⟨hu, hv, he, hvY, hv2⟩ := hS p hp
    obtain ⟨hx, hy, he', hyY, hy2⟩ := hS q hq
    have hprod : p.2 * q.2 ≤ D := by
      have hh := Nat.mul_le_mul (Nat.le_of_lt hv2) (Nat.le_of_lt hy2)
      dsimp [D]
      nlinarith
    exact conic_slope_injective hAB hv hy he he'
      (floor_index_cross_eq hv hy hprod heq)
  have himage : S.image f ⊆ Finset.Icc (z - 4 * (K : ℤ)) z := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hu, hv, he, hvY, hv2⟩ := hS p hp
    have hb := scaled_slope_band (a := (A : ℝ)) (b := (B : ℝ)) (k := (K : ℝ))
      (Y := (Y : ℝ)) (u := (p.1 : ℝ)) (v := (p.2 : ℝ))
      (by exact_mod_cast hA) (by exact_mod_cast hAB) (by positivity : (0 : ℝ) ≤ K)
      (by exact_mod_cast hBK) (by exact_mod_cast hYp) (by exact_mod_cast hvY)
      (by positivity : (0 : ℝ) ≤ p.1) (by exact_mod_cast he)
    have hD : (D : ℝ) = 4 * (Y : ℝ) ^ 2 := by dsimp [D]; norm_cast
    have hb' : (D : ℝ) * Real.sqrt ((B : ℝ) / A) - ((4 * K : ℕ) : ℝ) ≤
        (D : ℝ) * p.1 / p.2 ∧
        (D : ℝ) * p.1 / p.2 ≤ (D : ℝ) * Real.sqrt ((B : ℝ) / A) := by
      simpa only [hD, Nat.cast_mul, Nat.cast_ofNat] using hb
    apply Finset.mem_Icc.mpr
    constructor
    · have hh := Int.floor_mono hb'.1
      rw [Int.floor_sub_natCast] at hh
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh
    · exact Int.floor_mono hb'.2
  have hc := Finset.card_le_card himage
  rw [Finset.card_image_of_injOn hinj] at hc
  have hI : (Finset.Icc (z - 4 * (K : ℤ)) z).card = 4 * K + 1 := by
    rw [Int.card_Icc]
    omega
  rwa [hI] at hc

theorem eight_triangular_add_one (n : ℕ) :
    8 * triangular n + 1 = (2 * n + 1) ^ 2 := by
  have hd : 2 ∣ n * (n + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
  have he : 2 * triangular n = n * (n + 1) := by
    exact Nat.mul_div_cancel' hd
  nlinarith

/-- A triangular-product collision gives exactly the balanced conic used above. -/
theorem triangular_product_collision_conic {i j k l : ℕ}
    (h : triangular i * triangular j = triangular k * triangular l) :
    triangular i * (2 * j + 1) ^ 2 + triangular k =
      triangular k * (2 * l + 1) ^ 2 + triangular i := by
  rw [← eight_triangular_add_one j, ← eight_triangular_add_one l]
  nlinarith

end TriangularProductSpacing


/-!
Finite global collision bounds obtained by partitioning the second denominator
into dyadic shells. Tuples have the form `((i,j),(k,l))`; both indexing maps
are explicitly proved injective on each fiber.
-/

-- Credit: @marbin2050

namespace TriangularProductSpacing

private theorem two_triangular (n : ℕ) : 2 * triangular n = n * (n + 1) := by
  have h := eight_triangular_add_one n
  nlinarith

theorem triangular_pos {n : ℕ} (hn : 0 < n) : 0 < triangular n := by
  change 0 < n * (n + 1) / 2
  apply Nat.div_pos _ (by decide)
  have h := Nat.mul_le_mul (show 1 ≤ n by omega) (show 2 ≤ n + 1 by omega)
  simpa using h

theorem triangular_strict_mono {i k : ℕ} (hik : i < k) : triangular i < triangular k := by
  have h := Nat.mul_le_mul (show i + 1 ≤ k by omega) (show i + 2 ≤ k + 1 by omega)
  nlinarith [two_triangular i, two_triangular k]

theorem triangular_le_square {k : ℕ} (hk : 0 < k) : triangular k ≤ k ^ 2 := by
  have h := Nat.mul_le_mul_left k (show k + 1 ≤ 2 * k by omega)
  nlinarith [two_triangular k]

/-- Count all finite collisions with bounded first indices and denominator length. -/
theorem global_collision_card_bound
    (S : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (N L : ℕ)
    (hS : ∀ p ∈ S, 0 < p.1.1 ∧ p.1.1 < p.2.1 ∧ p.2.1 ≤ N ∧
      0 < p.1.2 ∧ 0 < p.2.2 ∧ 2 * p.2.2 + 1 < 2 ^ L ∧
      triangular p.1.1 * triangular p.1.2 = triangular p.2.1 * triangular p.2.2) :
    S.card ≤ L * N ^ 2 * (4 * N + 1) := by
  classical
  let f : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ × ℕ :=
    fun p => (p.1.1, p.2.1, Nat.log 2 (2 * p.2.2 + 1))
  let g : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ :=
    fun p => (2 * p.1.2 + 1, 2 * p.2.2 + 1)
  let T := ((Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N) ×ˢ (Finset.range L))).filter
    (fun b : ℕ × ℕ × ℕ => b.1 < b.2.1)
  have hmap : ∀ p ∈ S, f p ∈ T := by
    intro p hp
    obtain ⟨hi, hik, hkN, hj, hl, hL, hcol⟩ := hS p hp
    have hs : Nat.log 2 (2 * p.2.2 + 1) < L :=
      (Nat.log_lt_iff_lt_pow (by decide) (by omega)).2 hL
    change (p.1.1, p.2.1, Nat.log 2 (2 * p.2.2 + 1)) ∈ T
    apply Finset.mem_filter.mpr
    refine ⟨?_, hik⟩
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hi, by omega⟩, ?_⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(show 1 ≤ p.2.1 by omega), hkN⟩,
      Finset.mem_range.mpr hs⟩
  have hfiber : ∀ b ∈ T, (S.filter (fun p => f p = b)).card ≤ 4 * N + 1 := by
    rintro ⟨i, k, s⟩ hb
    obtain ⟨hbbase, hik⟩ := Finset.mem_filter.mp hb
    have hbinfo : (1 ≤ i ∧ i ≤ N) ∧ (1 ≤ k ∧ k ≤ N) ∧ s < L := by
      simpa only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] using hbbase
    obtain ⟨⟨hi, hiN⟩, ⟨⟨hk, hkN⟩, hsL⟩⟩ := hbinfo
    let F := S.filter (fun p => f p = (i, k, s))
    have hginj : Set.InjOn g (F : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
      intro p hp q hq heq
      obtain ⟨hpS, hpf⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqS, hqf⟩ := Finset.mem_filter.mp hq
      have hi' : p.1.1 = q.1.1 := by
        have hh := congrArg (fun b : ℕ × ℕ × ℕ => b.1) (hpf.trans hqf.symm)
        exact hh
      have hk' : p.2.1 = q.2.1 := by
        have hh := congrArg (fun b : ℕ × ℕ × ℕ => b.2.1) (hpf.trans hqf.symm)
        exact hh
      have hj' : p.1.2 = q.1.2 := by
        have hh := congrArg Prod.fst heq
        dsimp [g] at hh
        omega
      have hl' : p.2.2 = q.2.2 := by
        have hh := congrArg Prod.snd heq
        dsimp [g] at hh
        omega
      exact Prod.ext (Prod.ext hi' hj') (Prod.ext hk' hl')
    have hshell : ∀ q ∈ F.image g, 0 < q.1 ∧ 0 < q.2 ∧
        triangular i * q.1 ^ 2 + triangular k = triangular k * q.2 ^ 2 + triangular i ∧
        2 ^ s ≤ q.2 ∧ q.2 < 2 * 2 ^ s := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hpS, hpf⟩ := Finset.mem_filter.mp hp
      obtain ⟨hip, hikp, hkp, hjp, hlp, hLp, hcol⟩ := hS p hpS
      have hi' : p.1.1 = i := congrArg (fun b : ℕ × ℕ × ℕ => b.1) hpf
      have hk' : p.2.1 = k := congrArg (fun b : ℕ × ℕ × ℕ => b.2.1) hpf
      have hs' : Nat.log 2 (2 * p.2.2 + 1) = s :=
        congrArg (fun b : ℕ × ℕ × ℕ => b.2.2) hpf
      have hlow := Nat.pow_log_le_self 2 (show 2 * p.2.2 + 1 ≠ 0 by omega)
      have hhigh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * p.2.2 + 1)
      rw [hs'] at hlow hhigh
      rw [pow_succ] at hhigh
      have he := triangular_product_collision_conic hcol
      rw [hi', hk'] at he
      exact ⟨by dsimp [g]; omega, by dsimp [g]; omega, he, hlow, by simpa [g, Nat.mul_comm] using hhigh⟩
    have hA : 0 < triangular i := triangular_pos hi
    have hAB : triangular i < triangular k := triangular_strict_mono hik
    have hBK : triangular k ≤ N ^ 2 * triangular i := by
      have h₁ := triangular_le_square hk
      have h₂ := Nat.pow_le_pow_left hkN 2
      have h₃ : N ^ 2 ≤ N ^ 2 * triangular i := Nat.le_mul_of_pos_right _ hA
      omega
    have hcount := dyadic_shell_card_bound (F.image g) (triangular i) (triangular k) N (2 ^ s)
      hA hAB hBK hshell
    rw [Finset.card_image_of_injOn hginj] at hcount
    exact hcount
  have hT : T.card ≤ N * (N * L) := by
    have h := Finset.card_filter_le
      (s := (Finset.Icc 1 N) ×ˢ ((Finset.Icc 1 N) ×ˢ (Finset.range L)))
      (p := fun b : ℕ × ℕ × ℕ => b.1 < b.2.1)
    simpa [T, Finset.card_product, Nat.card_Icc] using h
  calc
    S.card ≤ (4 * N + 1) * T.card := Finset.card_le_mul_card_image_of_maps_to hmap _ hfiber
    _ ≤ (4 * N + 1) * (N * (N * L)) := Nat.mul_le_mul_left _ hT
    _ = L * N ^ 2 * (4 * N + 1) := by ring

end TriangularProductSpacing


/-! A direct global upper bound for the registered zero-inclusive count. -/

namespace TriangularProductOrder

lemma twice_triangular (i : ℕ) : 2 * triangular i = i * (i + 1) := by
  rw [triangular, Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one i)]

lemma index_le_triangular (i : ℕ) : i ≤ triangular i := by
  have h := twice_triangular i
  rcases i with _ | i
  · simp [triangular]
  · nlinarith

lemma product_index_bound {x i j : ℕ}
    (h : triangular i * triangular j ≤ x) :
    (i : ℝ) * j ≤ 2 * Real.sqrt x := by
  have hi : i * i ≤ 2 * triangular i := by
    have := twice_triangular i
    nlinarith
  have hj : j * j ≤ 2 * triangular j := by
    have := twice_triangular j
    nlinarith
  have hm := Nat.mul_le_mul hi hj
  have hn : (i * j) ^ 2 ≤ 4 * x := by nlinarith
  have hr : ((i : ℝ) * j) ^ 2 ≤ 4 * (x : ℝ) := by exact_mod_cast hn
  have hs := Real.sq_sqrt (Nat.cast_nonneg x)
  have hsp := Real.sqrt_nonneg (x : ℝ)
  nlinarith [sq_nonneg ((i : ℝ) * j - 2 * Real.sqrt x)]

lemma column_bound {x i j : ℕ} (hi : 0 < i)
    (h : triangular i * triangular j ≤ x) :
    j ≤ ⌊2 * Real.sqrt x / i⌋₊ := by
  have hip : (0 : ℝ) < i := by exact_mod_cast hi
  apply (Nat.le_floor_iff (by positivity)).2
  apply (le_div_iff₀ hip).2
  simpa [mul_comm] using product_index_bound h

lemma count_le_floor_sum (x : ℕ) :
    count x ≤ 1 + ∑ i ∈ Finset.Icc 1 x, ⌊2 * Real.sqrt x / i⌋₊ := by
  classical
  let rows : ℕ → Finset ℕ := fun i =>
    (Finset.Icc 1 ⌊2 * Real.sqrt x / i⌋₊).image (fun j => triangular i * triangular j)
  have cover : ((Finset.range (x + 1)).filter fun m =>
      ∃ i j : ℕ, triangular i * triangular j = m) ⊆
      insert 0 ((Finset.Icc 1 x).biUnion rows) := by
    intro m hm
    obtain ⟨hmx, i, j, hij⟩ := Finset.mem_filter.mp hm
    by_cases hm0 : m = 0
    · simp [hm0]
    have hi : 0 < i := by
      by_contra hi
      have : i = 0 := by omega
      simp [this, triangular] at hij
      exact hm0 hij.symm
    have hj : 0 < j := by
      by_contra hj
      have : j = 0 := by omega
      simp [this, triangular] at hij
      exact hm0 hij.symm
    have hprod : triangular i * triangular j ≤ x := by
      rw [hij]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hmx)
    have hix : i ≤ x := calc
      i ≤ triangular i := index_le_triangular i
      _ ≤ triangular i * triangular j := Nat.le_mul_of_pos_right _ (by
        have := index_le_triangular j
        omega)
      _ ≤ x := hprod
    apply Finset.mem_insert_of_mem
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_Icc.mpr ⟨hi, hix⟩, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj, column_bound hi hprod⟩, hij⟩
  calc
    count x ≤ (insert 0 ((Finset.Icc 1 x).biUnion rows)).card :=
      Finset.card_le_card cover
    _ ≤ 1 + ((Finset.Icc 1 x).biUnion rows).card := by
      have := Finset.card_insert_le 0 ((Finset.Icc 1 x).biUnion rows)
      omega
    _ ≤ 1 + ∑ i ∈ Finset.Icc 1 x, (rows i).card :=
      Nat.add_le_add_left Finset.card_biUnion_le 1
    _ ≤ 1 + ∑ i ∈ Finset.Icc 1 x, ⌊2 * Real.sqrt x / i⌋₊ := by
      gcongr with i hi
      exact (Finset.card_image_le).trans (by simp)

lemma count_le_harmonic (x : ℕ) :
    (count x : ℝ) ≤ 1 + 2 * Real.sqrt x * (harmonic x : ℝ) := by
  have hc : (count x : ℝ) ≤
      1 + ∑ i ∈ Finset.Icc 1 x, (⌊2 * Real.sqrt x / i⌋₊ : ℝ) := by
    exact_mod_cast count_le_floor_sum x
  calc
    (count x : ℝ) ≤
        1 + ∑ i ∈ Finset.Icc 1 x, (⌊2 * Real.sqrt x / i⌋₊ : ℝ) := hc
    _ ≤ 1 + ∑ i ∈ Finset.Icc 1 x, 2 * Real.sqrt x / i := by
      gcongr with i hi
      exact Nat.floor_le (by positivity)
    _ = 1 + 2 * Real.sqrt x * (harmonic x : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      simp [Finset.mul_sum, div_eq_mul_inv]

lemma count_le_sqrt_log (x : ℕ) :
    (count x : ℝ) ≤ 1 + 2 * Real.sqrt x * (1 + Real.log x) := by
  exact (count_le_harmonic x).trans
    (by gcongr; exact harmonic_le_one_add_log x)

lemma count_upper_order {x : ℕ} (hx : 3 ≤ x) :
    (count x : ℝ) ≤ 5 * (Real.sqrt x * Real.log x) := by
  have hxp : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast hx))
  have hs : 1 ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact_mod_cast (show 1 ≤ x by omega)
  have hprod : 1 ≤ Real.sqrt x * Real.log x :=
    one_le_mul_of_one_le_of_one_le hs hlog
  have hmul : 2 * Real.sqrt x ≤ 2 * Real.sqrt x * Real.log x := by
    exact le_mul_of_one_le_right (by positivity) hlog
  nlinarith [count_le_sqrt_log x]

end TriangularProductOrder


namespace TriangularProductOrder

lemma card_le_image_add_collisions {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [LinearOrder γ]
    (s : Finset α) (f : α → β) (row : α → γ)
    (hrow : ∀ a ∈ s, ∀ b ∈ s, row a = row b → f a = f b → a = b) :
    s.card ≤ (s.image f).card +
      ((s ×ˢ s).filter fun p => row p.1 < row p.2 ∧ f p.1 = f p.2).card := by
  classical
  let c := (s ×ˢ s).filter fun p => row p.1 < row p.2 ∧ f p.1 = f p.2
  let bad := c.image Prod.snd
  have hinj : Set.InjOn f ((s \ bad : Finset α) : Set α) := by
    intro a ha b hb hab
    obtain ⟨has, han⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbs, hbn⟩ := Finset.mem_sdiff.mp hb
    rcases lt_trichotomy (row a) (row b) with hlt | heq | hgt
    · exact False.elim (hbn (Finset.mem_image.mpr
        ⟨(a,b), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨has,hbs⟩, hlt,hab⟩, rfl⟩))
    · exact hrow a has b hbs heq hab
    · exact False.elim (han (Finset.mem_image.mpr
        ⟨(b,a), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hbs,has⟩, hgt,hab.symm⟩, rfl⟩))
  have hgood : (s \ bad).card ≤ (s.image f).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_image Finset.sdiff_subset)
  exact (Finset.card_le_card_sdiff_add_card (s := s) (t := bad)).trans
    (Nat.add_le_add hgood Finset.card_image_le)

def packet (t : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range t).biUnion fun r =>
    (Finset.Ico (2 ^ r) (2 ^ (r+1))) ×ˢ
      (Finset.Ico (2 ^ (8*t-r)) (2 ^ (8*t-r+1)))

lemma packet_card (t : ℕ) : (packet t).card = t * 2 ^ (8*t) := by
  unfold packet
  rw [Finset.card_biUnion]
  · have hs : ∀ r ∈ Finset.range t,
        ((Finset.Ico (2 ^ r) (2 ^ (r+1))) ×ˢ
          (Finset.Ico (2 ^ (8*t-r)) (2 ^ (8*t-r+1)))).card = 2 ^ (8*t) := by
      intro r hr
      have hr' := Finset.mem_range.mp hr
      have hrt : r ≤ 8*t := by omega
      rw [Finset.card_product]
      simp only [Nat.card_Ico, pow_succ]
      have h₁ : 2 ^ r * 2 - 2 ^ r = 2 ^ r := by omega
      have h₂ : 2 ^ (8*t-r) * 2 - 2 ^ (8*t-r) = 2 ^ (8*t-r) := by omega
      rw [h₁,h₂,← pow_add,Nat.add_sub_of_le hrt]
    rw [Finset.sum_congr rfl hs]
    simp
  · intro r hr q hq hne
    apply Finset.disjoint_left.mpr
    intro p hp hqp
    have hpr := Finset.mem_Ico.mp (Finset.mem_product.mp hp).1
    have hpq := Finset.mem_Ico.mp (Finset.mem_product.mp hqp).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hh : 2 ^ (r+1) ≤ 2 ^ q :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hh : 2 ^ (q+1) ≤ 2 ^ r :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega

lemma packet_bounds {t : ℕ} {p : ℕ × ℕ} (hp : p ∈ packet t) :
    0 < p.1 ∧ p.1 ≤ 2^t ∧ 0 < p.2 ∧
      2*p.2+1 < 2^(8*t+4) ∧ triangular p.1 * triangular p.2 ≤ 2^(16*t+4) := by
  obtain ⟨r,hr,hp⟩ := Finset.mem_biUnion.mp hp
  have hrt := Finset.mem_range.mp hr
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp
  obtain ⟨hil,hiu⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hjl,hju⟩ := Finset.mem_Ico.mp hj
  have hip : 0 < p.1 := lt_of_lt_of_le (by positivity) hil
  have hjp : 0 < p.2 := lt_of_lt_of_le (by positivity) hjl
  have hiN : p.1 ≤ 2^t := hiu.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hjN : p.2 < 2^(8*t+1) := hju.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hv : 2*p.2+1 < 2^(8*t+4) := by
    have he : 2^(8*t+4) = 2^(8*t+1)*8 := by
      rw [show 8*t+4 = (8*t+1)+3 by omega,pow_add]
      norm_num
    rw [he]
    have hh : 0 < 2^(8*t+1) := by positivity
    omega
  have hm : p.1 * p.2 ≤ 2^(8*t+2) := by
    have hh := Nat.mul_le_mul hiu.le hju.le
    have he : r+1+(8*t-r+1) = 8*t+2 := by omega
    rw [← pow_add,he] at hh
    exact hh
  have hti : triangular p.1 ≤ p.1^2 := by
    have := twice_triangular p.1
    nlinarith
  have htj : triangular p.2 ≤ p.2^2 := by
    have := twice_triangular p.2
    nlinarith
  have htp := Nat.mul_le_mul hti htj
  have hsq := Nat.pow_le_pow_left hm 2
  have he : (2^(8*t+2))^2 = 2^(16*t+4) := by
    rw [← pow_mul]
    congr 1
    omega
  rw [he] at hsq
  have hbound : triangular p.1 * triangular p.2 ≤ 2^(16*t+4) := by
    nlinarith
  exact ⟨hip,hiN,hjp,hv,hbound⟩

lemma triangular_injective : Function.Injective triangular := by
  intro i j hij
  have hi := twice_triangular i
  have hj := twice_triangular j
  rw [hij] at hi
  nlinarith

lemma packet_row_injective {t : ℕ} {p q : ℕ × ℕ}
    (hp : p ∈ packet t) (_hq : q ∈ packet t)
    (hrow : p.1 = q.1)
    (hprod : triangular p.1 * triangular p.2 = triangular q.1 * triangular q.2) :
    p = q := by
  apply Prod.ext hrow
  have hi : 0 < triangular p.1 :=
    lt_of_lt_of_le (packet_bounds hp).1 (index_le_triangular p.1)
  rw [← hrow] at hprod
  exact triangular_injective (Nat.eq_of_mul_eq_mul_left hi hprod)

lemma count_mono : Monotone count := by
  classical
  intro x y hxy
  unfold count
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    ((Finset.mem_range.mp hm).trans_le (Nat.add_le_add_right hxy 1)),hp⟩

lemma packet_image_le_count (t : ℕ) :
    ((packet t).image (fun p => triangular p.1 * triangular p.2)).card ≤
      count (2^(16*t+4)) := by
  classical
  unfold count
  apply Finset.card_le_card
  intro m hm
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
  have hh := (packet_bounds hp).2.2.2.2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    p.1,p.2,rfl⟩

lemma packet_loss_bound (t : ℕ) :
    t * 2^(8*t) ≤ count (2^(16*t+4)) +
      (((packet t) ×ˢ (packet t)).filter fun p =>
        p.1.1 < p.2.1 ∧
          triangular p.1.1 * triangular p.1.2 =
            triangular p.2.1 * triangular p.2.2).card := by
  classical
  have hh := card_le_image_add_collisions (packet t)
    (fun p => triangular p.1 * triangular p.2) Prod.fst
    (fun p hp q hq => packet_row_injective hp hq)
  rw [packet_card] at hh
  exact hh.trans (Nat.add_le_add_right (packet_image_le_count t) _)

lemma collision_bound_small {t : ℕ} (ht : 2 ≤ t) :
    2 * ((8*t+4) * (2^t)^2 * (4*2^t+1)) ≤ t * 2^(8*t) := by
  have hN : 1 ≤ (2:ℕ)^t := Nat.one_le_pow t 2 (by decide)
  have h100 : 100 ≤ (2:ℕ)^(5*t) :=
    (by norm_num : 100 ≤ (2:ℕ)^10).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h3 : ((2:ℕ)^t)^3 = 2^(3*t) := by
    rw [← pow_mul]
    congr 1
    omega
  calc
    2 * ((8*t+4) * (2^t)^2 * (4*2^t+1)) ≤
        2 * ((10*t) * (2^t)^2 * (5*2^t)) := by
      gcongr <;> omega
    _ = 100*t*2^(3*t) := by rw [← h3]; ring
    _ ≤ t*2^(3*t)*2^(5*t) := by
      nlinarith [Nat.mul_le_mul_left (t*2^(3*t)) h100]
    _ = t*2^(8*t) := by
      rw [mul_assoc,← pow_add]
      congr 2
      omega

lemma sample_lower_of_collision_bound {t : ℕ} (ht : 2 ≤ t)
    (hc : (((packet t) ×ˢ (packet t)).filter fun p =>
        p.1.1 < p.2.1 ∧
          triangular p.1.1 * triangular p.1.2 =
            triangular p.2.1 * triangular p.2.2).card ≤
      (8*t+4) * (2^t)^2 * (4*2^t+1)) :
    t * 2^(8*t) ≤ 2 * count (2^(16*t+4)) := by
  classical
  have hh := packet_loss_bound t
  have he := collision_bound_small ht
  omega

lemma packet_collision_bound (t : ℕ) :
    (((packet t) ×ˢ (packet t)).filter fun p =>
        p.1.1 < p.2.1 ∧
          triangular p.1.1 * triangular p.1.2 =
            triangular p.2.1 * triangular p.2.2).card ≤
      (8*t+4) * (2^t)^2 * (4*2^t+1) := by
  classical
  apply TriangularProductSpacing.global_collision_card_bound
  intro p hp
  obtain ⟨hp,hlt,hcol⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hp
  have ha := packet_bounds hp
  have hb := packet_bounds hq
  exact ⟨ha.1,hlt,hb.2.1,ha.2.2.1,hb.2.2.1,hb.2.2.2.1,hcol⟩

lemma sample_lower {t : ℕ} (ht : 2 ≤ t) :
    t * 2^(8*t) ≤ 2 * count (2^(16*t+4)) :=
  sample_lower_of_collision_bound ht (packet_collision_bound t)

end TriangularProductOrder


/-!
# Interpolating a sparse counting lower bound

For a monotone natural-valued function, lower bounds at `2^(16*t+4)` yield
a uniform real lower bound of order `sqrt(x)*log(x)`. The proof uses the
integer parameter `(Nat.log 2 x-4)/16`, without an asymptotic interpolation axiom.
-/

namespace TriangularProductInterpolation

/-- An explicit cutoff and positive constant for interpolation between the
given sparse sample points. The logarithm in the conclusion is natural. -/
theorem explicit_lower_bound (f : ℕ → ℕ) (hmono : Monotone f)
    (hsample : ∀ t : ℕ, 2 ≤ t → t*2^(8*t) ≤ 2*f (2^(16*t+4)))
    (x : ℕ) (hx : 2^36 ≤ x) :
    (1:ℝ)/100000 * Real.sqrt (x:ℝ) * Real.log (x:ℝ) ≤ (f x:ℝ) := by
  have hxpos : 0 < x := lt_of_lt_of_le (by decide : 0 < (2:ℕ)^36) hx
  have hlog36 : 36 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hx
  let t := (Nat.log 2 x-4)/16
  have ht : 2 ≤ t := by dsimp [t]; omega
  have hlo : 16*t+4 ≤ Nat.log 2 x := by dsimp [t]; omega
  have hhi : Nat.log 2 x+1 ≤ 16*t+20 := by dsimp [t]; omega
  have hsample_le : 2^(16*t+4) ≤ x :=
    Nat.pow_le_of_le_log hxpos.ne' hlo
  have hupper : x < 2^(16*t+20) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).trans_le
      (Nat.pow_le_pow_right (by decide) hhi)
  have hf : (t:ℝ)*(2:ℝ)^(8*t) ≤ 2*(f x:ℝ) := by
    exact_mod_cast (hsample t ht).trans (Nat.mul_le_mul_left 2 (hmono hsample_le))
  have hupR : (x:ℝ) ≤ (2:ℝ)^(16*t+20) := by exact_mod_cast hupper.le
  have hsquare : ((2:ℝ)^(8*t+10))^2 = (2:ℝ)^(16*t+20) := by
    rw [← pow_mul]
    congr 1
    omega
  have hsqrt : Real.sqrt (x:ℝ) ≤ 1024*(2:ℝ)^(8*t) := by
    have hh : Real.sqrt (x:ℝ) ≤ (2:ℝ)^(8*t+10) :=
      (Real.sqrt_le_left (by positivity)).mpr (by rw [hsquare]; exact hupR)
    simpa only [pow_add,show (2:ℝ)^10=1024 by norm_num,mul_comm] using hh
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at this ⊢
    exact this
  have hlogR : Real.log (x:ℝ) ≤ 36*(t:ℝ) := by
    have hp : (0:ℝ) < x := by exact_mod_cast hxpos
    have hlog := Real.log_le_log hp hupR
    rw [Real.log_pow] at hlog
    have hb := mul_le_mul_of_nonneg_left hlog2
      (by positivity : (0:ℝ) ≤ (16*t+20:ℕ))
    have htR : (2:ℝ) ≤ t := by exact_mod_cast ht
    push_cast at hlog hb
    linarith only [hlog,hb,htR]
  have hlognonneg : 0 ≤ Real.log (x:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hprod := mul_le_mul hsqrt hlogR hlognonneg
    (by positivity : (0:ℝ) ≤ 1024*(2:ℝ)^(8*t))
  have htotal : Real.sqrt (x:ℝ)*Real.log (x:ℝ) ≤ 73728*(f x:ℝ) := by
    linarith only [hprod,hf]
  have hfnonneg : (0:ℝ) ≤ (f x:ℝ) := Nat.cast_nonneg _
  linarith only [htotal,hfnonneg]

end TriangularProductInterpolation

theorem OMA.solution : type_of% @OMA.S_oeis_a085780.main := by
  refine ⟨(1 : ℝ) / 100000, 5, by norm_num, by norm_num, (2 : ℕ)^36, ?_⟩
  intro x hx
  constructor
  · simpa only [mul_assoc] using
      TriangularProductInterpolation.explicit_lower_bound count
        TriangularProductOrder.count_mono
        (fun t ht => TriangularProductOrder.sample_lower ht) x hx
  · apply TriangularProductOrder.count_upper_order
    have hcut : 3 ≤ (2 : ℕ)^36 := by norm_num
    exact hcut.trans hx
