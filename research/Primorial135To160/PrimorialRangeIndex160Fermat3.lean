import PrimorialRangeIndex160Fermat2

/-! Kernel-checked Fermat exclusions, at most32 per module. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
namespace PrimorialRange.Index160

theorem fail_group_12 :
    ([1018081, 1018579, 1018757, 1020521, 1021337, 1021721, 1022117, 1023703] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_13 :
    ([1024873, 1025987, 1026169, 1026827, 1027907, 1027921, 1028171, 1029389] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_14 :
    ([1029649, 1029901, 1030189, 1030231, 1031167, 1032173, 1032247, 1033133] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_15 :
    ([1033177, 1033723, 1034273, 1035071, 1035883, 1035911, 1036597, 1037999] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

end PrimorialRange.Index160
