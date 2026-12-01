import PrimorialRangeIndex159Data

/-! Kernel-checked Fermat exclusions, at most32 per module. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
namespace PrimorialRange.Index159

theorem fail_group_0 :
    ([885481, 891127, 896773, 896809, 902491, 908209, 909947, 913711] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

theorem fail_group_1 :
    ([915749, 919357, 919537, 921551, 925003, 925219, 925363, 930901] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

theorem fail_group_2 :
    ([931081, 932531, 935089, 936799, 938177, 938477, 938957, 942841] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

theorem fail_group_3 :
    ([944159, 944423, 944759, 948667, 949469, 950141, 950561, 953233] : List ℕ).all (failsFermat Q 1292) = true := by decide +kernel

end PrimorialRange.Index159
