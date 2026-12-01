import PrimorialRangeIndex151
import PrimorialRangeIndex152
import PrimorialRangeIndex153
import PrimorialRangeIndex154
import PrimorialRangeIndex155

/-! Five further exact A038771 terms and their registered semiprime predicate. -/
namespace PrimorialRange

theorem semiprime_151_155 (n : ℕ) (hlo : 151 ≤ n) (hhi : n ≤ 155) :
    (OeisA38771.a n).IsSemiprime := by
  interval_cases n
  · exact Index151.semiprime
  · exact Index152.semiprime
  · exact Index153.semiprime
  · exact Index154.semiprime
  · exact Index155.semiprime

theorem exact_values_151_155 :
    OeisA38771.a 151 = 898343 ∧
    OeisA38771.a 152 = 891127 ∧
    OeisA38771.a 153 = 822649 ∧
    OeisA38771.a 154 = 870473 ∧
    OeisA38771.a 155 = 930131 :=
  ⟨Index151.exact_value, Index152.exact_value, Index153.exact_value, Index154.exact_value, Index155.exact_value⟩

end PrimorialRange
