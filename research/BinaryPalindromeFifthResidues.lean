import BinaryPalindromeCubeBridge

/-!
# Lifted interval sieve for binary palindromes and their fifth powers

The normalization bridge adapts the checked cube proof by @marbin2050.
The finite frontier records successive low-bit lifts, never an enumeration
of all residues modulo 2^25. It leaves only the two extreme residues.
-/

namespace BinaryPalindromeFifthResidues

theorem fifth_prefix_inequalities {x w : ℕ} (hx : 0 < x) (hw : 0 < w)
    (hp : (Nat.digits 2 x).reverse = Nat.digits 2 x)
    (h5 : (Nat.digits 2 (x ^ 5)).reverse = Nat.digits 2 (x ^ 5)) :
    let v : ℕ := Nat.ofDigits 2 ((Nat.digitsAppend 2 w (x % 2 ^ w)).reverse)
    let u : ℕ := Nat.ofDigits 2 ((Nat.digitsAppend 2 w (x ^ 5 % 2 ^ w)).reverse)
    ∃ q : Fin 5,
      (v : ℝ) ^ 5 < (u + 1 : ℝ) * ((2 : ℝ) ^ (w - 1)) ^ 4 * 2 ^ q.val ∧
      (u : ℝ) * ((2 : ℝ) ^ (w - 1)) ^ 4 * 2 ^ q.val < (v + 1 : ℝ) ^ 5 := by
  let e := (Nat.digits 2 x).length - 1
  let f := (Nat.digits 2 (x ^ 5)).length - 1
  have hx5 : 0 < x ^ 5 := pow_pos hx _
  have hL : 0 < (Nat.digits 2 x).length := List.length_pos_iff.mpr
    (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have hC : 0 < (Nat.digits 2 (x ^ 5)).length := List.length_pos_iff.mpr
    (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have he : (Nat.digits 2 x).length = e + 1 := by dsimp [e]; omega
  have hf : (Nat.digits 2 (x ^ 5)).length = f + 1 := by dsimp [f]; omega
  have hloX : 2 ^ e ≤ x := (Nat.lt_digits_length_iff (by decide) x).mp (by omega)
  have hhiX : x < 2 ^ (e + 1) := (Nat.digits_length_le_iff (by decide) x).mp (by omega)
  have hloPower : 2 ^ (5 * e) ≤ x ^ 5 := by
    simpa [mul_comm 5 e, pow_mul] using Nat.pow_le_pow_left hloX 5
  have hhiPower : x ^ 5 < 2 ^ (5 * e + 5) := by
    have hh := Nat.pow_lt_pow_left hhiX (by decide : 5 ≠ 0)
    convert hh using 1
    rw [← pow_mul]
    congr 1
    ring
  have hfl : 5 * e ≤ f := by
    have hh := (Nat.lt_digits_length_iff (by decide) (x ^ 5)).mpr hloPower
    omega
  have hfu : f < 5 * e + 5 := by
    have hh := (Nat.digits_length_le_iff (by decide) (x ^ 5)).mpr hhiPower
    omega
  let q : Fin 5 := ⟨f - 5 * e, by omega⟩
  have hfq : f = 5 * e + q.val := by dsimp [q]; omega
  let y : ℝ := (x : ℝ) / (2 : ℝ) ^ e
  let z : ℝ := (x ^ 5 : ℕ) / (2 : ℝ) ^ f
  let D : ℝ := (2 : ℝ) ^ (w - 1)
  let v : ℕ := Nat.ofDigits 2 ((Nat.digitsAppend 2 w (x % 2 ^ w)).reverse)
  let u : ℕ := Nat.ofDigits 2 ((Nat.digitsAppend 2 w (x ^ 5 % 2 ^ w)).reverse)
  have hV : (v : ℝ) ≤ y * D ∧ y * D < v + 1 := BinaryPalindromeCubeBridge.padded_prefix_window hx hw hp
  have hU : (u : ℝ) ≤ z * D ∧ z * D < u + 1 := BinaryPalindromeCubeBridge.padded_prefix_window hx5 hw h5
  have hpow : (2 : ℝ) ^ f = ((2 : ℝ) ^ e) ^ 5 * 2 ^ q.val := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hrel : y ^ 5 = z * 2 ^ q.val := by
    dsimp only [y, z]
    rw [hpow]
    push_cast
    field_simp
  have hrelD : (y * D) ^ 5 = (z * D) * (D ^ 4 * 2 ^ q.val) := by
    rw [mul_pow, hrel]
    ring
  have hD : 0 < D ^ 4 * 2 ^ q.val := by dsimp [D]; positivity
  refine ⟨q, ?_, ?_⟩
  · calc (v : ℝ) ^ 5 ≤ (y * D) ^ 5 := pow_le_pow_left₀ (by positivity) hV.1 5
      _ = (z * D) * (D ^ 4 * 2 ^ q.val) := hrelD
      _ < (u + 1) * (D ^ 4 * 2 ^ q.val) := mul_lt_mul_of_pos_right hU.2 hD
      _ = (u + 1 : ℝ) * D ^ 4 * 2 ^ q.val := by ring
  · calc (u : ℝ) * D ^ 4 * 2 ^ q.val = u * (D ^ 4 * 2 ^ q.val) := by ring
      _ ≤ (z * D) * (D ^ 4 * 2 ^ q.val) := mul_le_mul_of_nonneg_right hU.1 hD.le
      _ = (y * D) ^ 5 := hrelD.symm
      _ < (v + 1 : ℝ) ^ 5 := pow_lt_pow_left₀ hV.2 (by dsimp [y, D]; positivity) (by decide)

private def frontier (w : Nat) : Finset Nat :=
  match w with
  | 1 => {1}
  | 2 => {1, 3}
  | 3 => {1, 3, 5, 7}
  | 4 => {1, 9, 11, 13, 15}
  | 5 => {1, 9, 11, 13, 25, 31}
  | 6 => {1, 25, 41, 45, 63}
  | 7 => {1, 25, 105, 109, 127}
  | 8 => {1, 105, 109, 153, 255}
  | 9 => {1, 109, 153, 361, 365, 511}
  | 10 => {1, 365, 621, 873, 1023}
  | 11 => {1, 365, 1645, 1897, 2047}
  | 12 => {1, 1645, 2413, 3945, 4095}
  | 13 => {1, 1645, 2413, 5741, 8191}
  | 14 => {1, 5741, 9837, 10605, 16383}
  | 15 => {1, 9837, 26989, 32767}
  | 16 => {1, 9837, 42605, 65535}
  | 17 => {1, 42605, 131071}
  | 18 => {1, 42605, 173677, 262143}
  | 19 => {1, 304749, 524287}
  | 20 => {1, 829037, 1048575}
  | 21 => {1, 829037, 2097151}
  | 22 => {1, 829037, 4194303}
  | 23 => {1, 829037, 8388607}
  | 24 => {1, 9217645, 16777215}
  | 25 => {1, 33554431}
  | _ => {}

private def reverseWord (w r : ℕ) : ℕ :=
  Nat.ofDigits 2 ((Nat.digitsAppend 2 w r).reverse)

private def passes (w r : ℕ) : Prop :=
  ∃ q : Fin 5,
    (reverseWord w r)^5 < (reverseWord w (r^5 % 2^w)+1)*(2^(w-1))^4*2^q.val ∧
    reverseWord w (r^5 % 2^w)*(2^(w-1))^4*2^q.val < (reverseWord w r+1)^5

private instance (w r : ℕ) : Decidable (passes w r) := by
  unfold passes
  infer_instance

set_option maxHeartbeats 8000000 in
/-- Only the listed low-bit lifts survive at each of the 24 transitions. -/
private theorem lift_certificate : ∀ i : Fin 24, ∀ r ∈ frontier (i.val+1), ∀ b : Fin 2,
    passes (i.val+2) (r+b.val*2^(i.val+1)) →
      r+b.val*2^(i.val+1) ∈ frontier (i.val+2) := by
  decide +kernel

private lemma passes_of_pair {x : ℕ} (hx : 0 < x)
    (hp : (Nat.digits 2 x).reverse = Nat.digits 2 x)
    (h5 : (Nat.digits 2 (x^5)).reverse = Nat.digits 2 (x^5))
    (w : ℕ) (hw : 0 < w) : passes w (x % 2^w) := by
  obtain ⟨q,hlo,hhi⟩ := fifth_prefix_inequalities hx hw hp h5
  refine ⟨q,?_,?_⟩
  · dsimp [reverseWord]
    rw [← Nat.pow_mod]
    exact_mod_cast hlo
  · dsimp [reverseWord]
    rw [← Nat.pow_mod]
    exact_mod_cast hhi

private lemma residue_lift (x w : ℕ) : ∃ b : Fin 2,
    x % 2^(w+1) = x % 2^w + b.val*2^w := by
  let r := x % 2^(w+1)
  have hr : r < 2^(w+1) := Nat.mod_lt _ (by positivity)
  have hq : r / 2^w < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    simpa [pow_succ,Nat.mul_comm] using hr)
  refine ⟨⟨r / 2^w,hq⟩,?_⟩
  have hm : r % 2^w = x % 2^w := by
    exact Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (by omega : w ≤ w+1))
  have he := Nat.mod_add_div r (2^w)
  rw [hm] at he
  dsimp only
  simpa [Nat.mul_comm] using he.symm

/-- Positive binary palindromes with palindromic fifth power have only the
two extreme residues modulo 2^25. All word lengths, including padded ones,
are covered by the prefix lemma. -/
theorem fifth_pair_residues {x : ℕ} (hx : 0 < x)
    (hp : (Nat.digits 2 x).reverse = Nat.digits 2 x)
    (h5 : (Nat.digits 2 (x^5)).reverse = Nat.digits 2 (x^5)) :
    x % 2^25 = 1 ∨ x % 2^25 = 2^25-1 := by
  have stages : ∀ k : ℕ, k ≤ 24 → x % 2^(k+1) ∈ frontier (k+1) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa [frontier] using BinaryPalindromeCubeBridge.palindrome_is_odd hx hp
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      obtain ⟨b,hb⟩ := residue_lift x (k+1)
      have ht := passes_of_pair hx hp h5 (k+2) (by omega)
      rw [hb] at ht
      have hs := lift_certificate ⟨k,by omega⟩ (x % 2^(k+1)) prev b ht
      rwa [← hb] at hs
  have hfinal := stages 24 (by decide)
  change x % 33554432 = 1 ∨ x % 33554432 = 33554431
  simpa [frontier] using hfinal

end BinaryPalindromeFifthResidues
