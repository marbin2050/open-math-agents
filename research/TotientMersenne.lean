import FormalConjectures.OEIS.«233566»

/-! Positive Mersenne-prime families for Sun's prime-square totient conjecture.
Large Mersenne primality is an explicit input, never asserted by this module. -/
namespace TotientMersenne

lemma odd_scaled_totient {d s : ℕ} (hd : Odd d) (hphi : d.totient = 2 ^ s) (t : ℕ) :
    (d * 2 ^ (t + 1)).totient = 2 ^ (s + t) := by
  rw [Nat.totient_mul (hd.coprime_two_right.pow_right (t + 1)),
    Nat.totient_prime_pow_succ Nat.prime_two t, hphi]
  simp only [Nat.reduceSub, mul_one, ← pow_add]

/-- If phi(d)=2^s and d is odd, adjoining t+1 factors of two gives a witness
at exponent s+t+2. The witness prime is explicitly 2. -/
theorem odd_transfer {d s : ℕ} (hd : Odd d) (hphi : d.totient = 2 ^ s) (t : ℕ)
    (hM : (2 ^ (s + t + 2) - 1).Prime) :
    2 < d * 2 ^ (t + 1) + 2 ∧
      (2 : ℕ).Prime ∧ (2 ^ 2 * (d * 2 ^ (t + 1) + 2 - 2).totient - 1).Prime := by
  have hdpos : 0 < d := by obtain ⟨k, hk⟩ := hd; omega
  have hmpos : 0 < d * 2 ^ (t + 1) := Nat.mul_pos hdpos (by positivity)
  refine ⟨by omega, Nat.prime_two, ?_⟩
  have heq : 2 ^ 2 * (d * 2 ^ (t + 1) + 2 - 2).totient - 1 = 2 ^ (s + t + 2) - 1 := by
    rw [Nat.add_sub_cancel, odd_scaled_totient hd hphi, ← pow_add]
    congr 2
    omega
  rw [heq]
  exact hM

theorem odd_transfer_positive_power {d s t : ℕ} (hd : Odd d)
    (hphi : d.totient = 2 ^ s) (ht : 1 ≤ t)
    (hM : (2 ^ (t + s + 1) - 1).Prime) :
    ∃ p < d * 2 ^ t + 2, p.Prime ∧ (p ^ 2 * (d * 2 ^ t + 2 - p).totient - 1).Prime := by
  have he : s + (t - 1) + 2 = t + s + 1 := by omega
  obtain ⟨hlt, hp, hq⟩ := odd_transfer hd hphi (t - 1) (by simpa only [he] using hM)
  refine ⟨2, ?_, hp, ?_⟩
  · simpa only [Nat.sub_add_cancel ht] using hlt
  · simpa only [Nat.sub_add_cancel ht] using hq

/-- Exact exponent form requested for odd d: m=d*2^(e-1-s), with e>=s+2. -/
theorem odd_transfer_exponent {d s e : ℕ} (hd : Odd d)
    (hphi : d.totient = 2 ^ s) (he : s + 2 ≤ e) (hM : (2 ^ e - 1).Prime) :
    ∃ p < d * 2 ^ (e - 1 - s) + 2,
      p.Prime ∧ (p ^ 2 * (d * 2 ^ (e - 1 - s) + 2 - p).totient - 1).Prime := by
  apply odd_transfer_positive_power hd hphi (by omega)
  simpa only [show e - 1 - s + s + 1 = e by omega] using hM

/-- Every Mersenne prime of exponent e>=2 supplies the explicit witness p=2. -/
theorem power_two_explicit {e : ℕ} (he : 2 ≤ e) (hM : (2 ^ e - 1).Prime) :
    2 < 2 + 2 ^ (e - 1) ∧ (2 : ℕ).Prime ∧
      (2 ^ 2 * (2 + 2 ^ (e - 1) - 2).totient - 1).Prime := by
  have hexp : e - 2 + 1 = e - 1 := by omega
  have h := odd_transfer (d := 1) (s := 0) (by decide) (by simp) (e - 2)
    (by simpa only [zero_add, Nat.sub_add_cancel he] using hM)
  simpa only [one_mul, hexp, Nat.add_comm (2 ^ (e - 1)) 2] using h

/-- The exact Sun predicate, specialized to n=2+2^(e-1). -/
theorem power_two_witness {e : ℕ} (he : 2 ≤ e) (hM : (2 ^ e - 1).Prime) :
    ∃ p < 2 + 2 ^ (e - 1), p.Prime ∧
      (p ^ 2 * (2 + 2 ^ (e - 1) - p).totient - 1).Prime := by
  obtain ⟨hlt, hp, hq⟩ := power_two_explicit he hM
  exact ⟨2, hlt, hp, hq⟩

lemma first_five_fermat_primes : (3 : ℕ).Prime ∧ (5 : ℕ).Prime ∧
    (17 : ℕ).Prime ∧ (257 : ℕ).Prime ∧ (65537 : ℕ).Prime := by
  norm_num

lemma first_five_fermat_totients : (3 : ℕ).totient = 2 ^ 1 ∧ (5 : ℕ).totient = 2 ^ 2 ∧
    (17 : ℕ).totient = 2 ^ 4 ∧ (257 : ℕ).totient = 2 ^ 8 ∧ (65537 : ℕ).totient = 2 ^ 16 := by
  obtain ⟨h3, h5, h17, h257, h65537⟩ := first_five_fermat_primes
  norm_num [Nat.totient_prime h3, Nat.totient_prime h5, Nat.totient_prime h17,
    Nat.totient_prime h257, Nat.totient_prime h65537]

end TotientMersenne
