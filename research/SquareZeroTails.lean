import Mathlib
import FormalConjectures.OEIS.«214560»
import SquareResidueMultiplicity

/-!
# Elementary upper-block tails for the zero digits of squares

The new observation is injectivity of `n ↦ n^2 / 2^(k+1)` on `n ≥ 2^k`.
It gives a weighted tail bound using words of length k+2, rather than 2k+3.
The fixed-length binary-word counting and padding proofs below are adapted
with credit from @csjune, PR129757, commit
814dd24c235cc4d18f7fe10e7c31ef22d3006d2e. The upper-block injection and its
application are independent additions. Source sequence: https://oeis.org/A214560.
-/

namespace SquareZeroTails

/-- The upper block of a square determines its root once the root is large
enough compared with the block width. -/
theorem square_high_block_injective (k : ℕ) :
    Set.InjOn (fun n : ℕ => n^2 / 2^(k+1)) (Set.Ici (2^k)) := by
  have order (a b : ℕ) (ha : 2^k ≤ a) (hb : 2^k ≤ b)
      (he : a^2 / 2^(k+1)=b^2 / 2^(k+1)) : a ≤ b := by
    by_contra! hlt
    have hs : (b+1)^2 ≤ a^2 := Nat.pow_le_pow_left (by omega) 2
    have hd : 2^(k+1) ≤ 2*b := by rw [pow_succ']; omega
    have hr := Nat.mod_lt (a^2) (by positivity : 0 < 2^(k+1))
    have har := Nat.mod_add_div (a^2) (2^(k+1))
    have hbr := Nat.mod_add_div (b^2) (2^(k+1))
    rw [he] at har
    have hclose : a^2 < b^2+2^(k+1) := by omega
    nlinarith only [hs,hd,hclose]
  intro a ha b hb he
  exact Nat.le_antisymm (order a b ha hb he) (order b a hb ha he.symm)

private lemma zeros_div_two_le (n : ℕ) :
    (Nat.digits 2 (n/2)).count 0 ≤ (Nat.digits 2 n).count 0 := by
  by_cases hn : n=0
  · simp [hn]
  · rw [Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero hn)]
    simp only [List.count_cons]
    split <;> omega

lemma zeros_div_pow_le (k n : ℕ) :
    (Nat.digits 2 (n/2^k)).count 0 ≤ (Nat.digits 2 n).count 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    simpa only [Nat.div_div_eq_div_mul,pow_succ'] using
      (ih (n/2)).trans (zeros_div_two_le n)

private lemma binary_counts (L : List ℕ) (hL : ∀ d ∈ L, d < 2) :
    L.count 0+L.count 1=L.length := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have h := ih (fun e he => hL e (List.mem_cons_of_mem _ he))
    have hd := hL d (by simp)
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;>
      simp only [List.count_cons,beq_self_eq_true,↓reduceIte,List.length_cons] <;>
      simp_all <;> omega

private lemma fixed_binary_weight (t l : ℕ) :
    ∑ L ∈ List.fixedLengthDigits (by decide : 1 < 2) l, t^L.count 1=(1+t)^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.fixedLengthDigits_succ_eq_disjiUnion,Finset.sum_disjiUnion]
    simp only [List.consFixedLengthDigits,List.cons.injEq,true_and,implies_true,
      Set.injOn_of_eq_iff_eq,Finset.sum_image]
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
    simp only [zero_add,List.count_cons]
    simp [pow_succ,← Finset.sum_mul,ih,Nat.mul_add]

private lemma few_zero_words (l x t : ℕ) (ht : 0 < t) :
    ((List.fixedLengthDigits (by decide : 1 < 2) l).filter
      (fun L => L.count 0 ≤ x)).card * t^(l-x) ≤ (1+t)^l := by
  classical
  let W := List.fixedLengthDigits (by decide : 1 < 2) l
  let S := W.filter (fun L => L.count 0 ≤ x)
  change S.card*t^(l-x) ≤ _
  calc
    S.card*t^(l-x) = ∑ _L ∈ S, t^(l-x) := by simp
    _ ≤ ∑ L ∈ S, t^L.count 1 := by
      apply Finset.sum_le_sum
      intro L hL
      obtain ⟨hw,hx⟩ := Finset.mem_filter.mp hL
      obtain ⟨hlen,hd⟩ := (List.mem_fixedLengthDigits_iff (by decide : 1 < 2)).mp hw
      have hc := binary_counts L hd
      apply Nat.pow_le_pow_right ht
      omega
    _ ≤ ∑ L ∈ W, t^L.count 1 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      exact fun _ _ _ => Nat.zero_le _
    _ = (1+t)^l := fixed_binary_weight t l

private lemma strip_pad (k : ℕ) (L : List ℕ) :
    (List.replicate k 1 ++ 0::L).dropWhile (fun d => d == 1)=0::L := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ,ih]

private lemma high_block_word_card (k budget : ℕ) :
    ((Finset.Ico (2^k) (2^(k+1))).filter (fun n => OeisA214560.a n ≤ budget)).card ≤
      ((List.fixedLengthDigits (by decide : 1 < 2) (k+2)).filter
        (fun L => L.count 0 ≤ budget+1)).card := by
  classical
  let F (n : ℕ) := List.replicate (k+1-(Nat.digits 2 (n^2/2^(k+1))).length) 1 ++
    0::Nat.digits 2 (n^2/2^(k+1))
  apply Finset.card_le_card_of_injOn F
  · intro n hn
    obtain ⟨hr,hx⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hr
    have hsq : n^2 < (2^(k+1))^2 := Nat.pow_lt_pow_left hhi (by decide)
    have hq : n^2/2^(k+1) < 2^(k+1) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(k+1))).mpr
      simpa only [pow_two] using hsq
    have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) (n^2/2^(k+1))).2 hq
    apply Finset.mem_filter.mpr
    constructor
    · apply (List.mem_fixedLengthDigits_iff (by decide : 1 < 2)).2
      constructor
      · simp only [F,List.length_append,List.length_replicate,List.length_cons]
        omega
      · intro d hd
        rcases List.mem_append.mp hd with h|h
        · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
          decide
        · rcases List.mem_cons.mp h with rfl|h
          · decide
          · exact Nat.digits_lt_base (by decide) h
    · have hn0 : n ≠ 0 := by
        have : 0 < (2:ℕ)^k := by positivity
        omega
      have hz : (Nat.digits 2 (n^2)).count 0 ≤ budget := by
        simpa only [OeisA214560.a,if_neg hn0] using hx
      have hqz := (zeros_div_pow_le (k+1) (n^2)).trans hz
      simpa [F,List.count_replicate] using Nat.add_le_add_right hqz 1
  · intro n hn m hm he
    have hh := congrArg (fun L : List ℕ => L.dropWhile (fun d => d == 1)) he
    simp only [F,strip_pad,List.cons.injEq,true_and] at hh
    have heq := congrArg (Nat.ofDigits 2) hh
    simp only [Nat.ofDigits_digits] at heq
    apply square_high_block_injective k
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
      (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1 heq

/-- A finite weighted tail bound using only the upper half of the square.
The root interval is `[2^k,2^(k+1))`, and `budget` counts all its square's zeros. -/
theorem dyadic_high_block_tail (k budget t : ℕ) (ht : 0 < t) :
    ((Finset.Ico (2^k) (2^(k+1))).filter (fun n => OeisA214560.a n ≤ budget)).card *
      t^(k+1-budget) ≤ (1+t)^(k+2) := by
  have h := Nat.mul_le_mul_right (t^(k+1-budget)) (high_block_word_card k budget)
  have hw := few_zero_words (k+2) (budget+1) t ht
  have he : k+2-(budget+1)=k+1-budget := by omega
  exact h.trans (by simpa only [he] using hw)

/-- A concrete tail at zero budget two fifths of the root bit length.
The shell has `2^(5*r-1)` roots, so its exceptional proportion is at most
`6*(243/256)^r`. This is a finite integer inequality. -/
theorem two_fifths_tail (r : ℕ) (hr : 0 < r) :
    ((Finset.Ico (2^(5*r-1)) (2^(5*r))).filter
      (fun n => OeisA214560.a n ≤ 2*r)).card * 8^r ≤ 3*243^r := by
  have h := dyadic_high_block_tail (5*r-1) (2*r) 2 (by decide)
  have hk : 5*r-1+1=5*r := by omega
  have hk2 : 5*r-1+2=5*r+1 := by omega
  simp only [hk,hk2,show 5*r-2*r=3*r by omega,show (1:ℕ)+2=3 by decide] at h
  have hp2 : (2:ℕ)^(3*r)=8^r := by rw [pow_mul]; rfl
  have hp3 : (3:ℕ)^(5*r+1)=3*243^r := by rw [pow_succ',pow_mul]; rfl
  simpa only [hp2,hp3] using h

private def encode (k v : ℕ) : List ℕ :=
  List.replicate (k-(Nat.digits 2 v).length) 1 ++ 0::Nat.digits 2 v

private def decode (L : List ℕ) : ℕ :=
  Nat.ofDigits 2 ((L.dropWhile (fun d => d == 1)).tail)

private lemma decode_encode (k v : ℕ) : decode (encode k v)=v := by
  simp only [decode,encode,strip_pad,List.tail_cons,Nat.ofDigits_digits]

private lemma encode_mem {k v budget : ℕ} (hv : v < 2^k)
    (hz : (Nat.digits 2 v).count 0 ≤ budget) :
    encode k v ∈ (List.fixedLengthDigits (by decide : 1 < 2) (k+1)).filter
      (fun L => L.count 0 ≤ budget+1) := by
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 2) v).2 hv
  apply Finset.mem_filter.mpr
  constructor
  · apply (List.mem_fixedLengthDigits_iff (by decide : 1 < 2)).2
    constructor
    · simp only [encode,List.length_append,List.length_replicate,List.length_cons]
      omega
    · intro d hd
      rcases List.mem_append.mp hd with h|h
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
        decide
      · rcases List.mem_cons.mp h with rfl|h
        · decide
        · exact Nat.digits_lt_base (by decide) h
  · simpa [encode,List.count_replicate] using Nat.add_le_add_right hz 1

/- The following digit-block decomposition is adapted from @csjune's
`digits_with_low_block` and `binary_count_split` in the cited PR. -/
private lemma digits_with_low_block {b h : ℕ} (hb : 1 < b) (hh : 0 < h)
    (L : List ℕ) (hL : ∀ d ∈ L, d < b) :
    Nat.digits b (Nat.ofDigits b L+b^L.length*h)=L++Nat.digits b h := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have htail : 0 < Nat.ofDigits b L+b^L.length*h := by positivity
    rw [Nat.ofDigits_cons,List.length_cons,pow_succ',
      show d+b*Nat.ofDigits b L+b*b^L.length*h =
        d+b*(Nat.ofDigits b L+b^L.length*h) by ring,
      Nat.digits_add b hb _ _ (hL d (by simp)) (Or.inr htail.ne'),
      ih (fun e he => hL e (List.mem_cons_of_mem _ he))]
    rfl

lemma zeros_mod_add_div_le (N k : ℕ) :
    (Nat.digits 2 (N%2^k)).count 0+(Nat.digits 2 (N/2^k)).count 0 ≤
      (Nat.digits 2 N).count 0 := by
  by_cases hN : 2^k ≤ N
  · let v := N%2^k
    let h := N/2^k
    have hv : v < 2^k := Nat.mod_lt _ (by positivity)
    have hh : 0 < h := Nat.div_pos hN (by positivity)
    have hr := digits_with_low_block (b := 2) (by decide) hh (Nat.digitsAppend 2 k v)
      (fun d hd => Nat.lt_of_mem_digitsAppend (by decide) _ _ hd)
    rw [Nat.length_digitsAppend (by decide) k hv,Nat.digitsAppend,
      Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits] at hr
    have hvh : v+2^k*h=N := Nat.mod_add_div _ _
    rw [hvh] at hr
    rw [hr]
    simp only [List.count_append,List.count_replicate_self]
    change _ ≤ (Nat.digits 2 v).count 0+_+(Nat.digits 2 h).count 0
    dsimp [v,h]
    omega
  · have hlt : N < 2^k := by omega
    simp only [Nat.mod_eq_of_lt hlt,Nat.div_eq_of_lt hlt,Nat.digits_zero,List.count_nil,
      Nat.add_zero,le_refl]

/-- Both canonical blocks suffice: the choice of a low-zero half has fibers
of size at most four in the low case and one in the high case. -/
theorem odd_two_block_tail (k budget t : ℕ) (ht : 0 < t) :
    ((Finset.Ico (2^k) (2^(k+1))).filter
      (fun n => Odd n ∧ OeisA214560.a n ≤ budget)).card *
      t^(k+1-budget/2) ≤ 5*(1+t)^(k+2) := by
  classical
  let S := (Finset.Ico (2^k) (2^(k+1))).filter
    (fun n => Odd n ∧ OeisA214560.a n ≤ budget)
  let r := budget/2
  let P (n : ℕ) := (Nat.digits 2 (n^2%2^(k+1))).count 0 ≤ r
  let E (n : ℕ) := if P n then encode (k+1) (n^2%2^(k+1))
    else encode (k+1) (n^2/2^(k+1))
  let W := (List.fixedLengthDigits (by decide : 1 < 2) (k+2)).filter
    (fun L => L.count 0 ≤ r+1)
  have memS {n : ℕ} (hn : n ∈ S) :
      2^k ≤ n ∧ n < 2^(k+1) ∧ Odd n ∧ OeisA214560.a n ≤ budget := by
    obtain ⟨hn,ho,hz⟩ := Finset.mem_filter.mp hn
    exact ⟨(Finset.mem_Ico.mp hn).1,(Finset.mem_Ico.mp hn).2,ho,hz⟩
  have hmap : ∀ n ∈ S, E n ∈ W := by
    intro n hn
    obtain ⟨hlo,hhi,ho,hz⟩ := memS hn
    by_cases hp : P n
    · dsimp [E]
      rw [if_pos hp]
      exact encode_mem (Nat.mod_lt _ (by positivity)) hp
    · have hn0 : n ≠ 0 := by
        have : 0 < (2:ℕ)^k := by positivity
        omega
      have hsum := zeros_mod_add_div_le (n^2) (k+1)
      have hz' : (Nat.digits 2 (n^2)).count 0 ≤ budget := by
        simpa only [OeisA214560.a,if_neg hn0] using hz
      have hh : (Nat.digits 2 (n^2/2^(k+1))).count 0 ≤ r := by dsimp [P,r] at *; omega
      have hq : n^2/2^(k+1) < 2^(k+1) := by
        apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(k+1))).mpr
        simpa only [pow_two] using Nat.pow_lt_pow_left hhi (by decide : 2 ≠ 0)
      dsimp [E]
      rw [if_neg hp]
      exact encode_mem hq hh
  have fiber (L : List ℕ) : (S.filter (fun n => E n=L)).card ≤ 5 := by
    let F := S.filter (fun n => E n=L)
    let Fl := F.filter P
    let Fh := F.filter (fun n => ¬P n)
    have roots {n : ℕ} (hn : n ∈ F) : n ∈ S := (Finset.mem_filter.mp hn).1
    have decoded {n : ℕ} (hn : n ∈ F) : decode (E n)=decode L :=
      congrArg decode (Finset.mem_filter.mp hn).2
    have low_eq {n : ℕ} (hn : n ∈ F) (hp : P n) : n^2%2^(k+1)=decode L := by
      simpa only [E,if_pos hp,decode_encode] using decoded hn
    have high_eq {n : ℕ} (hn : n ∈ F) (hp : ¬P n) : n^2/2^(k+1)=decode L := by
      simpa only [E,if_neg hp,decode_encode] using decoded hn
    have hl : Fl.card ≤ 4 := by
      apply SquareResidueMultiplicity.odd_square_fiber_card (k := k+1)
        (s := decode L) (by omega) Fl
      intro n hn
      obtain ⟨hn,hp⟩ := Finset.mem_filter.mp hn
      have hh := memS (roots hn)
      exact ⟨hh.2.1,hh.2.2.1,low_eq hn hp⟩
    have hh : Fh.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro n hn m hm
      obtain ⟨hn,hpn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hm,hpm⟩ := Finset.mem_filter.mp hm
      exact square_high_block_injective k (memS (roots hn)).1 (memS (roots hm)).1
        ((high_eq hn hpn).trans (high_eq hm hpm).symm)
    have he : F=Fl ∪ Fh := by ext n; simp [Fl,Fh]; tauto
    calc
      F.card = (Fl ∪ Fh).card := congrArg Finset.card he
      _ ≤ Fl.card+Fh.card := Finset.card_union_le _ _
      _ ≤ 5 := by omega
  have hcard : S.card ≤ W.card*5 := by
    by_contra! h
    obtain ⟨L,hL,hh⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap h
    exact (not_lt_of_ge (fiber L)) hh
  have hw := few_zero_words (k+2) (r+1) t ht
  have he : k+2-(r+1)=k+1-r := by omega
  change S.card*t^(k+1-r) ≤ _
  calc
    _ ≤ (W.card*5)*t^(k+1-r) := Nat.mul_le_mul_right _ hcard
    _ = 5*(W.card*t^(k+1-r)) := by ring
    _ ≤ 5*(1+t)^(k+2) := Nat.mul_le_mul_left 5 (by simpa only [he] using hw)

/-- A concrete four-fifths threshold for odd roots. The exceptional proportion
among the odd roots of the shell is at most `60*(243/256)^r`. -/
theorem four_fifths_odd_tail (r : ℕ) (hr : 0 < r) :
    ((Finset.Ico (2^(5*r-1)) (2^(5*r))).filter
      (fun n => Odd n ∧ OeisA214560.a n ≤ 4*r)).card * 8^r ≤ 15*243^r := by
  have h := odd_two_block_tail (5*r-1) (4*r) 2 (by decide)
  have hk : 5*r-1+1=5*r := by omega
  have hk2 : 5*r-1+2=5*r+1 := by omega
  have hhalf : 4*r/2=2*r := by omega
  simp only [hk,hk2,hhalf,show 5*r-2*r=3*r by omega,show (1:ℕ)+2=3 by decide] at h
  have hp2 : (2:ℕ)^(3*r)=8^r := by rw [pow_mul]; rfl
  have hp3 : (3:ℕ)^(5*r+1)=3*243^r := by rw [pow_succ',pow_mul]; rfl
  simpa only [hp2,hp3,← Nat.mul_assoc,show (5:ℕ)*3=15 by decide] using h

end SquareZeroTails
