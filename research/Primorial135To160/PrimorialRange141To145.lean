import PrimorialRangeIndex141
import PrimorialRangeIndex142
import PrimorialRangeIndex143
import PrimorialRangeIndex144
import PrimorialRangeIndex145

/-! Five further exact A038771 terms and their registered semiprime predicate. -/

namespace PrimorialRange

theorem semiprime_141_145 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 145) :
    (OeisA38771.a n).IsSemiprime := by
  interval_cases n
  · exact Index141.semiprime
  · exact Index142.semiprime
  · exact Index143.semiprime
  · exact Index144.semiprime
  · exact Index145.semiprime

theorem exact_values_141_145 :
    OeisA38771.a 141 = 693853 ∧ OeisA38771.a 142 = 744193 ∧
    OeisA38771.a 143 = 727609 ∧ OeisA38771.a 144 = 741317 ∧
    OeisA38771.a 145 = 727609 :=
  ⟨Index141.exact_value, Index142.exact_value, Index143.exact_value,
    Index144.exact_value, Index145.exact_value⟩

end PrimorialRange
