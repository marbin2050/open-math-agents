import PrimorialIndex135Exact
import PrimorialRange136To160

/-! The exact finite A038771 interval 135 through 160; the universal tail remains open. -/

namespace PrimorialRange

theorem exact_values_135_160 (n : ℕ) (hlo : 135 ≤ n) (hhi : n ≤ 160) :
    OeisA38771.a n = ([693347, 638257, 698069, 654481, 669043, 670697, 693853, 744193, 727609, 741317, 727609, 824851, 804413, 815153, 783221, 835781, 898343, 891127, 822649, 870473, 930131, 877969, 948509, 936799, 1033133, 1060459]: List ℕ).getD (n-135) 0 := by
  interval_cases n
  · change OeisA38771.a 135 = 693347
    exact PrimorialIndex135.exact_value_135
  · change OeisA38771.a 136 = 638257
    exact Index136.exact_value
  · change OeisA38771.a 137 = 698069
    exact Index137.exact_value
  · change OeisA38771.a 138 = 654481
    exact Index138.exact_value
  · change OeisA38771.a 139 = 669043
    exact Index139.exact_value
  · change OeisA38771.a 140 = 670697
    exact Index140.exact_value
  · change OeisA38771.a 141 = 693853
    exact Index141.exact_value
  · change OeisA38771.a 142 = 744193
    exact Index142.exact_value
  · change OeisA38771.a 143 = 727609
    exact Index143.exact_value
  · change OeisA38771.a 144 = 741317
    exact Index144.exact_value
  · change OeisA38771.a 145 = 727609
    exact Index145.exact_value
  · change OeisA38771.a 146 = 824851
    exact Index146.exact_value
  · change OeisA38771.a 147 = 804413
    exact Index147.exact_value
  · change OeisA38771.a 148 = 815153
    exact Index148.exact_value
  · change OeisA38771.a 149 = 783221
    exact Index149.exact_value
  · change OeisA38771.a 150 = 835781
    exact Index150.exact_value
  · change OeisA38771.a 151 = 898343
    exact Index151.exact_value
  · change OeisA38771.a 152 = 891127
    exact Index152.exact_value
  · change OeisA38771.a 153 = 822649
    exact Index153.exact_value
  · change OeisA38771.a 154 = 870473
    exact Index154.exact_value
  · change OeisA38771.a 155 = 930131
    exact Index155.exact_value
  · change OeisA38771.a 156 = 877969
    exact Index156.exact_value
  · change OeisA38771.a 157 = 948509
    exact Index157.exact_value
  · change OeisA38771.a 158 = 936799
    exact Index158.exact_value
  · change OeisA38771.a 159 = 1033133
    exact Index159.exact_value
  · change OeisA38771.a 160 = 1060459
    exact Index160.exact_value

theorem semiprime_135_160 (n : ℕ) (hlo : 135 ≤ n) (hhi : n ≤ 160) :
    (OeisA38771.a n).IsSemiprime := by
  by_cases hn : n = 135
  · subst n
    exact PrimorialIndex135.semiprime_135
  exact semiprime_136_160 n (by omega) hhi

end PrimorialRange
