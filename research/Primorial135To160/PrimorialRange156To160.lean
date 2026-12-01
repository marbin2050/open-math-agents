import PrimorialRangeIndex156
import PrimorialRangeIndex157
import PrimorialRangeIndex158
import PrimorialRangeIndex159
import PrimorialRangeIndex160

/-! Five further exact A038771 terms and their registered semiprime predicate. -/
namespace PrimorialRange

theorem semiprime_156_160 (n : ℕ) (hlo : 156 ≤ n) (hhi : n ≤ 160) :
    (OeisA38771.a n).IsSemiprime := by
  interval_cases n
  · exact Index156.semiprime
  · exact Index157.semiprime
  · exact Index158.semiprime
  · exact Index159.semiprime
  · exact Index160.semiprime

theorem exact_values_156_160 :
    OeisA38771.a 156 = 877969 ∧
    OeisA38771.a 157 = 948509 ∧
    OeisA38771.a 158 = 936799 ∧
    OeisA38771.a 159 = 1033133 ∧
    OeisA38771.a 160 = 1060459 :=
  ⟨Index156.exact_value, Index157.exact_value, Index158.exact_value, Index159.exact_value, Index160.exact_value⟩

end PrimorialRange
