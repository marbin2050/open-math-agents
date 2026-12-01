import PrimorialRangeArithmetic

/-! Factor a large rectangular cover through a checked short list of primes. -/
namespace PrimorialRange

theorem cover_by_prime_list (q c width : ℕ) (candidates primes : List ℕ)
    (hmem : ∀ i : Fin width, Tools.isPrimeB (q+i.val) = true → q+i.val ∈ primes)
    (hcover : ∀ i j : Fin primes.length,
      primes.get i * primes.get j < c → primes.get i * primes.get j ∈ candidates) :
    ∀ i j : Fin width,
      (Tools.isPrimeB (q+i.val) && Tools.isPrimeB (q+j.val) &&
        ((q+i.val)*(q+j.val) < c)) → (q+i.val)*(q+j.val) ∈ candidates := by
  intro i j h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hi, hj⟩, hlt⟩ := h
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp (hmem i hi)
  obtain ⟨b, hb⟩ := List.mem_iff_get.mp (hmem j hj)
  simpa only [ha, hb] using hcover a b (by simpa only [ha, hb] using hlt)

end PrimorialRange
