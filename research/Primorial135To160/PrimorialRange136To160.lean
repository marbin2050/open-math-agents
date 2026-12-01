import PrimorialRange136To140
import PrimorialRange141To145
import PrimorialRange146To150
import PrimorialRange151To155
import PrimorialRange156To160

/-! Twenty-five further exact A038771 terms; no universal assertion. -/
namespace PrimorialRange

theorem semiprime_136_160 (n : ℕ) (hlo : 136 ≤ n) (hhi : n ≤ 160) :
    (OeisA38771.a n).IsSemiprime := by
  by_cases h140 : n ≤ 140
  · exact semiprime_136_140 n hlo h140
  by_cases h145 : n ≤ 145
  · exact semiprime_141_145 n (by omega) h145
  by_cases h150 : n ≤ 150
  · exact semiprime_146_150 n (by omega) h150
  by_cases h155 : n ≤ 155
  · exact semiprime_151_155 n (by omega) h155
  exact semiprime_156_160 n (by omega) hhi

theorem exact_values_136_160 :
    (List.range 25).map (fun j => OeisA38771.a (136+j)) =
    [638257, 698069, 654481, 669043, 670697, 693853, 744193, 727609, 741317, 727609, 824851, 804413, 815153, 783221, 835781, 898343, 891127, 822649, 870473, 930131, 877969, 948509, 936799, 1033133, 1060459] := by
  change [OeisA38771.a 136, OeisA38771.a 137, OeisA38771.a 138, OeisA38771.a 139, OeisA38771.a 140, OeisA38771.a 141, OeisA38771.a 142, OeisA38771.a 143, OeisA38771.a 144, OeisA38771.a 145, OeisA38771.a 146, OeisA38771.a 147, OeisA38771.a 148, OeisA38771.a 149, OeisA38771.a 150, OeisA38771.a 151, OeisA38771.a 152, OeisA38771.a 153, OeisA38771.a 154, OeisA38771.a 155, OeisA38771.a 156, OeisA38771.a 157, OeisA38771.a 158, OeisA38771.a 159, OeisA38771.a 160] = _
  rw [Index136.exact_value, Index137.exact_value, Index138.exact_value, Index139.exact_value, Index140.exact_value, Index141.exact_value, Index142.exact_value, Index143.exact_value, Index144.exact_value, Index145.exact_value, Index146.exact_value, Index147.exact_value, Index148.exact_value, Index149.exact_value, Index150.exact_value, Index151.exact_value, Index152.exact_value, Index153.exact_value, Index154.exact_value, Index155.exact_value, Index156.exact_value, Index157.exact_value, Index158.exact_value, Index159.exact_value, Index160.exact_value]

end PrimorialRange
