import PrimorialRangeIndex160Fermat3

/-! Kernel-checked Fermat exclusions, at most32 per module. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
namespace PrimorialRange.Index160

theorem fail_group_16 :
    ([1038361, 1038551, 1038859, 1039559, 1039723, 1040279, 1040399, 1041541] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_17 :
    ([1041629, 1042297, 1042441, 1042963, 1044403, 1044413, 1044541, 1044929] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_18 :
    ([1045441, 1045853, 1046429, 1047847, 1048351, 1050223, 1050589, 1050827] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_19 :
    ([1051129, 1051159, 1051451, 1052507, 1052627, 1052651, 1053433, 1054693] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

end PrimorialRange.Index160
