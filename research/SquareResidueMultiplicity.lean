import Mathlib

/-!
Odd square roots modulo powers of two.
Two odd roots agree up to sign modulo the half modulus. Each resulting
residue has at most two lifts in the full interval, giving at most four roots.

Related prior formal work: @csjune's `lift_ascending` and `signed_square_lift`
in https://github.com/lefttosolve2/open-math-agents/pull/129757.
The application here bounds finite odd-root fibers; no priority is claimed
for the modular lifting observation.
-/

namespace SquareResidueMultiplicity

lemma power_dvd_other {k : ℕ} {a b : ℤ} (hk : 1 ≤ k)
    (ha : 2 ∣ a) (ha4 : ¬ 4 ∣ a) (hab : (2 : ℤ)^k ∣ a*b) :
    (2 : ℤ)^(k-1) ∣ b := by
  obtain ⟨c,rfl⟩ := ha
  have hc : ¬ (2 : ℤ) ∣ c := by
    rintro ⟨d,hd⟩
    apply ha4
    exact ⟨d,by omega⟩
  have he : (2 : ℤ)^k = 2 * (2 : ℤ)^(k-1) := by
    calc
      (2 : ℤ)^k = (2 : ℤ)^((k-1)+1) := by congr 1; omega
      _ = 2 * (2 : ℤ)^(k-1) := by rw [pow_succ]; ring
  have hd : (2 : ℤ)^(k-1) ∣ c*b := by
    have hh : 2 * (2 : ℤ)^(k-1) ∣ 2 * (c*b) := by
      simpa only [he,mul_assoc] using hab
    exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hh
  exact (Nat.prime_iff_prime_int.mp Nat.prime_two).pow_dvd_of_dvd_mul_left
    (k-1) hc hd

lemma odd_square_difference {k m n : ℕ} (hk : 1 ≤ k)
    (hm : Odd m) (hn : Odd n) (he : m^2 % 2^k = n^2 % 2^k) :
    (2 : ℤ)^(k-1) ∣ (m : ℤ)-n ∨ (2 : ℤ)^(k-1) ∣ (m : ℤ)+n := by
  have hmZ : Odd (m : ℤ) := by exact_mod_cast hm
  have hnZ : Odd (n : ℤ) := by exact_mod_cast hn
  obtain ⟨a,ha⟩ := hmZ
  obtain ⟨b,hb⟩ := hnZ
  have hsub : (2 : ℤ) ∣ (m : ℤ)-n := ⟨a-b,by omega⟩
  have hadd : (2 : ℤ) ∣ (m : ℤ)+n := ⟨a+b+1,by omega⟩
  have hfour : ¬ (4 : ℤ) ∣ (m : ℤ)-n ∨ ¬ (4 : ℤ) ∣ (m : ℤ)+n := by
    by_cases hs : (4 : ℤ) ∣ (m : ℤ)-n
    · right
      obtain ⟨u,hu⟩ := hs
      rintro ⟨v,hv⟩
      omega
    · exact Or.inl hs
  have hsq : (m : ZMod (2^k))^2 = (n : ZMod (2^k))^2 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff' (m^2) (n^2) (2^k)).mpr he
  have hprod : (2 : ℤ)^k ∣ ((m : ℤ)-n)*((m : ℤ)+n) := by
    have hh : (((2 : ℕ)^k : ℕ) : ℤ) ∣ ((m : ℤ)-n)*((m : ℤ)+n) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      linear_combination hsq
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh
  rcases hfour with hs | ha4
  · exact Or.inr (power_dvd_other hk hsub hs hprod)
  · exact Or.inl (power_dvd_other hk hadd ha4 (by simpa [mul_comm] using hprod))

/-- All odd roots lie in two residue classes modulo half the modulus. -/
lemma odd_square_classes {k m n : ℕ} (hk : 1 ≤ k)
    (hm : Odd m) (hn : Odd n) (he : m^2 % 2^k = n^2 % 2^k) :
    (m : ZMod (2^(k-1))) = (n : ZMod (2^(k-1))) ∨
      (m : ZMod (2^(k-1))) = -(n : ZMod (2^(k-1))) := by
  rcases odd_square_difference hk hm hn he with hs | ha
  · left
    apply sub_eq_zero.mp
    have hh : (((2 : ℕ)^(k-1) : ℕ) : ℤ) ∣ (m : ℤ)-n := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using hs
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
    simpa using hz
  · right
    apply eq_neg_iff_add_eq_zero.mpr
    have hh : (((2 : ℕ)^(k-1) : ℕ) : ℤ) ∣ (m : ℤ)+n := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ha
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh
    simpa using hz

/-- A finite odd square fiber in the complete residue interval has size at most four. -/
theorem odd_square_fiber_card {k s : ℕ} (hk : 1 ≤ k) (S : Finset ℕ)
    (hS : ∀ m ∈ S, m < 2^k ∧ Odd m ∧ m^2 % 2^k = s) :
    S.card ≤ 4 := by
  classical
  by_cases hnil : S = ∅
  · simp [hnil]
  obtain ⟨n,hn⟩ := Finset.nonempty_iff_ne_empty.mpr hnil
  let H : ℕ := 2^(k-1)
  have hH : 0 < H := by dsimp [H]; positivity
  have hmod : 2^k = 2*H := by
    dsimp [H]
    calc
      2^k = (2 : ℕ)^((k-1)+1) := by congr 1; omega
      _ = 2 * 2^(k-1) := by rw [pow_succ]; omega
  let f : ℕ → ZMod H × ℕ := fun m => (m,m/H)
  let T : Finset (ZMod H × ℕ) :=
    ({(n : ZMod H),-(n : ZMod H)} : Finset (ZMod H)) ×ˢ Finset.range 2
  have hmap : Set.MapsTo f (S : Set ℕ) (T : Set (ZMod H × ℕ)) := by
    intro m hm
    obtain ⟨hmk,hmo,hme⟩ := hS m hm
    obtain ⟨_,hno,hne⟩ := hS n hn
    have hc := odd_square_classes hk hmo hno (hme.trans hne.symm)
    have hq : m/H < 2 := (Nat.div_lt_iff_lt_mul hH).2 (by omega)
    apply Finset.mem_product.mpr
    exact ⟨by simpa [f] using hc,Finset.mem_range.mpr hq⟩
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro a _ha b _hb he
    have hr : a % H = b % H :=
      (ZMod.natCast_eq_natCast_iff' a b H).mp (congrArg Prod.fst he)
    have hq : a/H = b/H := congrArg Prod.snd he
    have ha := Nat.mod_add_div a H
    have hb := Nat.mod_add_div b H
    rw [hr,hq] at ha
    omega
  calc
    S.card ≤ T.card := Finset.card_le_card_of_injOn f hmap hinj
    _ ≤ 4 := by
      dsimp [T]
      rw [Finset.card_product,Finset.card_range]
      have hc := Finset.card_insert_le (n : ZMod H)
        ({-(n : ZMod H)} : Finset (ZMod H))
      simp only [Finset.card_singleton] at hc
      omega

theorem odd_square_residues_card_le_four (k s : ℕ) (hk : 3 ≤ k) :
    ((Finset.range (2^k)).filter fun m => Odd m ∧ m^2 % 2^k = s).card ≤ 4 := by
  apply odd_square_fiber_card (k := k) (s := s) (by omega)
  intro m hm
  obtain ⟨hm,hodd,hs⟩ := Finset.mem_filter.mp hm
  exact ⟨Finset.mem_range.mp hm,hodd,hs⟩

end SquareResidueMultiplicity
