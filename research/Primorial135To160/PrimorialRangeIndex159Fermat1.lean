import PrimorialRangeIndex159Fermat0

/-! Kernel-checked Fermat exclusions, at most32 per module. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
namespace PrimorialRange.Index159

theorem fail_group_4 :
    ([954493, 954529, 955523, 958297, 958879, 959311, 960391, 960761] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

theorem fail_group_5 :
    ([961577, 962261, 964099, 964993, 965389, 966289, 966887, 968087] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

theorem fail_group_6 :
    ([968207, 970171, 971107, 972053, 973013, 974069, 974153, 975703] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

theorem fail_group_7 :
    ([976357, 977699, 978251, 979571, 979739, 980051, 982081, 982543] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

end PrimorialRange.Index159
