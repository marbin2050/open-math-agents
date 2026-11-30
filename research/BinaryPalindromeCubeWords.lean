import Mathlib

/-!
Fixed-width binary word identities for the cube-palindrome classification.
The lists below are identified with Mathlib's padded digit lists by uniqueness.
Credit: @marbin2050, with assistance from Codex.
-/

namespace BinaryPalindromeCubeWords

private lemma reverse_high_word (L : List ℕ) (k : ℕ)
    (hL : ∀ d ∈ L, d < 2) (hk : L.length ≤ k) :
    Nat.ofDigits 2 ((Nat.digitsAppend 2 (k + 1) (2 ^ k + Nat.ofDigits 2 L)).reverse) =
      1 + 2 ^ (k - L.length + 1) * Nat.ofDigits 2 L.reverse := by
  let W := L ++ List.replicate (k - L.length) 0 ++ [1]
  have hlen : W.length = k + 1 := by simp [W]; omega
  have hd : ∀ d ∈ W, d < 2 := by
    intro d hd
    simp only [W, List.mem_append, List.mem_replicate, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · rcases hd with hd | ⟨_, rfl⟩
      · exact hL d hd
      · decide
    · decide
  have hval : Nat.ofDigits 2 W = 2 ^ k + Nat.ofDigits 2 L := by
    simp [W, Nat.ofDigits_append]
    rw [← pow_add, show L.length + (k - L.length) = k by omega]
    omega
  have hw : Nat.digitsAppend 2 (k + 1) (2 ^ k + Nat.ofDigits 2 L) = W := by
    rw [← hval]
    exact (Nat.setInvOn_digitsAppend_ofDigits (by decide) (k + 1)).1 ⟨hlen, hd⟩
  rw [hw]
  simp [W, List.reverse_append, Nat.ofDigits_append, Nat.ofDigits_cons, pow_succ]
  ring

theorem word_three (k : ℕ) (hk : 9 ≤ k) :
    ((Nat.ofDigits 2 ((Nat.digitsAppend 2 (k + 1) (2 ^ k + 3)).reverse) : ℕ) : ℝ) =
      3 * ((2 ^ k : ℕ) : ℝ) / 2 + 1 := by
  have he := reverse_high_word [1, 1] k (by simp) (by simpa using (show 2 ≤ k by omega))
  norm_num [Nat.ofDigits_cons] at he
  rw [show k - 2 + 1 = k - 1 by omega] at he
  rw [he]
  push_cast
  have hp : (2 : ℝ) ^ k = 2 ^ (k - 1) * 2 := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  rw [hp]
  ring

theorem word_twenty_seven (k : ℕ) (hk : 9 ≤ k) :
    ((Nat.ofDigits 2 ((Nat.digitsAppend 2 (k + 1) (2 ^ k + 27)).reverse) : ℕ) : ℝ) =
      27 * ((2 ^ k : ℕ) : ℝ) / 16 + 1 := by
  have he := reverse_high_word [1, 1, 0, 1, 1] k (by simp)
    (by simpa using (show 5 ≤ k by omega))
  norm_num [Nat.ofDigits_cons] at he
  rw [show k - 5 + 1 = k - 4 by omega] at he
  rw [he]
  push_cast
  have hp : (2 : ℝ) ^ k = 2 ^ (k - 4) * 16 := by
    calc (2 : ℝ) ^ k = 2 ^ ((k - 4) + 4) := by congr 1; omega
         _ = 2 ^ (k - 4) * 16 := by rw [pow_add]; norm_num
  rw [hp]
  ring

private lemma ones_value (k : ℕ) : Nat.ofDigits 2 (List.replicate k 1) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    omega

theorem word_minus_one (k : ℕ) (_hk : 9 ≤ k) :
    ((Nat.ofDigits 2 ((Nat.digitsAppend 2 (k + 1) (2 ^ k - 1)).reverse) : ℕ) : ℝ) =
      2 * ((2 ^ k : ℕ) : ℝ) - 2 := by
  let W := List.replicate k 1 ++ [0]
  have hlen : W.length = k + 1 := by simp [W]
  have hd : ∀ d ∈ W, d < 2 := by
    intro d hd
    simp only [W, List.mem_append, List.mem_replicate, List.mem_singleton] at hd
    rcases hd with ⟨_, rfl⟩ | rfl <;> decide
  have hval : Nat.ofDigits 2 W = 2 ^ k - 1 := by
    simp only [W, Nat.ofDigits_append_zero]
    have := ones_value k
    omega
  have hw : Nat.digitsAppend 2 (k + 1) (2 ^ k - 1) = W := by
    rw [← hval]
    exact (Nat.setInvOn_digitsAppend_ofDigits (by decide) (k + 1)).1 ⟨hlen, hd⟩
  rw [hw]
  simp only [W, List.reverse_append, List.reverse_singleton, List.reverse_replicate,
    List.singleton_append, Nat.ofDigits_cons, zero_add]
  have h := ones_value k
  have hr : ((Nat.ofDigits 2 (List.replicate k 1) : ℕ) : ℝ) + 1 = ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at hr ⊢
  linarith

end BinaryPalindromeCubeWords

#print axioms BinaryPalindromeCubeWords.word_three
#print axioms BinaryPalindromeCubeWords.word_twenty_seven
#print axioms BinaryPalindromeCubeWords.word_minus_one
