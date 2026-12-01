import PrimorialRangeIndex160Fermat1

/-! Kernel-checked Fermat exclusions, at most32 per module. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
namespace PrimorialRange.Index160

theorem fail_group_8 :
    ([995779, 996977, 997517, 998911, 999697, 999919, 1001101, 1001603] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_9 :
    ([1001677, 1003043, 1003643, 1003883, 1004713, 1004767, 1005973, 1006661] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_10 :
    ([1007287, 1008869, 1009241, 1009829, 1009961, 1011133, 1011811, 1012343] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_11 :
    ([1013039, 1013473, 1014383, 1015103, 1015439, 1015943, 1016317, 1017937] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

end PrimorialRange.Index160
