import PrimorialRange135To160
import PrimorialRange136To160

/-! Original-predicate guards and axiom audits for the final finite interval. -/
example (n : ℕ) (hlo : 135 ≤ n) (hhi : n ≤ 160) :
    type_of% (OeisA38771.conjecture2 n) :=
  PrimorialRange.semiprime_135_160 n hlo hhi

example (n : ℕ) (hlo : 136 ≤ n) (hhi : n ≤ 160) :
    type_of% (OeisA38771.conjecture2 n) :=
  PrimorialRange.semiprime_136_160 n hlo hhi

#print axioms PrimorialRange.semiprime_135_160
#print axioms PrimorialRange.exact_values_135_160
#print axioms PrimorialRange.semiprime_136_160
#print axioms PrimorialRange.exact_values_136_160
#print axioms PrimorialRange.cover_by_prime_list
#print axioms PrimorialRange.FastReplay.compact_sound
#print axioms PrimorialRange.ECPP.rough_sound
#print axioms PrimorialRange.Pocklington.pock_of
