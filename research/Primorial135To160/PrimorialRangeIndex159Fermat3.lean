import PrimorialRangeIndex159Fermat2

/-! Kernel-checked Fermat exclusions, at most32 per module. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
namespace PrimorialRange.Index159

theorem fail_group_12 :
    ([1004713, 1004767, 1005929, 1005973, 1006661, 1007287, 1008869, 1009241] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

theorem fail_group_13 :
    ([1009829, 1009961, 1011133, 1011811, 1012343, 1013039, 1013473, 1014383] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

theorem fail_group_14 :
    ([1015103, 1015439, 1015943, 1016317, 1017937, 1018081, 1018579, 1018757] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

theorem fail_group_15 :
    ([1020521, 1021337, 1021721, 1022117, 1022867, 1023703, 1024873, 1025987] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

end PrimorialRange.Index159
