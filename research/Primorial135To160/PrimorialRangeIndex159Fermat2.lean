import PrimorialRangeIndex159Fermat1

/-! Kernel-checked Fermat exclusions, at most32 per module. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
namespace PrimorialRange.Index159

theorem fail_group_8 :
    ([983623, 983933, 984449, 985373, 985793, 987109, 987307, 988027] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

theorem fail_group_9 :
    ([988991, 989449, 989701, 990167, 991391, 991847, 993403, 994009] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

theorem fail_group_10 :
    ([995297, 995563, 995779, 996977, 997517, 998401, 998911, 999697] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

theorem fail_group_11 :
    ([999919, 1000283, 1001101, 1001603, 1001677, 1003043, 1003643, 1003883] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

end PrimorialRange.Index159
