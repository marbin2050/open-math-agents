import PrimorialRangeIndex160Data

/-! Kernel-checked Fermat exclusions, at most32 per module. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
namespace PrimorialRange.Index160

theorem fail_group_0 :
    ([896809, 902491, 908209, 915749, 919537, 921551, 925219, 925363] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_1 :
    ([930901, 931081, 935089, 936799, 938477, 938957, 942841, 944159] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_2 :
    ([944423, 944759, 948667, 950141, 950561, 954493, 954529, 955523] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

theorem fail_group_3 :
    ([958297, 959311, 960391, 961577, 962261, 964099, 964993, 965389] : List ℕ).all (failsFermat Q 1302) = true := by decide +kernel

end PrimorialRange.Index160
