import PrimorialRangeIndex136
import PrimorialRangeIndex137
import PrimorialRangeIndex138
import PrimorialRangeIndex139
import PrimorialRangeIndex140

/-! Five additional exact A038771 terms and their original semiprime predicate. -/

namespace PrimorialRange

theorem semiprime_136_140 (n : ℕ) (hlo : 136 ≤ n) (hhi : n ≤ 140) :
    (OeisA38771.a n).IsSemiprime := by
  interval_cases n
  · exact Index136.semiprime
  · exact Index137.semiprime
  · exact Index138.semiprime
  · exact Index139.semiprime
  · exact Index140.semiprime

theorem exact_values_136_140 :
    OeisA38771.a 136 = 638257 ∧ OeisA38771.a 137 = 698069 ∧
    OeisA38771.a 138 = 654481 ∧ OeisA38771.a 139 = 669043 ∧
    OeisA38771.a 140 = 670697 :=
  ⟨Index136.exact_value, Index137.exact_value, Index138.exact_value,
    Index139.exact_value, Index140.exact_value⟩

end PrimorialRange
