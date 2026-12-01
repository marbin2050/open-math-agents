import PrimorialRangeIndex146
import PrimorialRangeIndex147
import PrimorialRangeIndex148
import PrimorialRangeIndex149
import PrimorialRangeIndex150

/-! Five further exact A038771 terms and their registered semiprime predicate. -/
namespace PrimorialRange

theorem semiprime_146_150 (n : ℕ) (hlo : 146 ≤ n) (hhi : n ≤ 150) :
    (OeisA38771.a n).IsSemiprime := by
  interval_cases n
  · exact Index146.semiprime
  · exact Index147.semiprime
  · exact Index148.semiprime
  · exact Index149.semiprime
  · exact Index150.semiprime

theorem exact_values_146_150 :
    OeisA38771.a 146 = 824851 ∧
    OeisA38771.a 147 = 804413 ∧
    OeisA38771.a 148 = 815153 ∧
    OeisA38771.a 149 = 783221 ∧
    OeisA38771.a 150 = 835781 :=
  ⟨Index146.exact_value, Index147.exact_value, Index148.exact_value, Index149.exact_value, Index150.exact_value⟩

end PrimorialRange
