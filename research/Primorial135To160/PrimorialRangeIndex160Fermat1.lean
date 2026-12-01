import PrimorialRangeIndex160Fermat0

/-! Kernel-checked Fermat exclusions, at most32 per module. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
namespace PrimorialRange.Index160

theorem fail_group_4 :
    ([966289, 966887, 968087, 968207, 971107, 973013, 974069, 974153] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_5 :
    ([975703, 976357, 978251, 979571, 979739, 980051, 982081, 982543] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_6 :
    ([983623, 983933, 984449, 985373, 985793, 987307, 988027, 989449] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_7 :
    ([989701, 990167, 991391, 991847, 993403, 994009, 995297, 995563] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

end PrimorialRange.Index160
