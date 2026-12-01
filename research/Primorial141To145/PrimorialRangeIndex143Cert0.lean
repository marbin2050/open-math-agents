import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index143

theorem ecpp_47 : Nat.Prime 0x60927fb4bf2efbd3fd :=
  PrimorialRange.FastReplay.compact_sound 0x60927fb4bf2efbd3fd 0x0 0x2961b27b1afa71cdc7 0x6a26a79345e755910 0x1036233400179613 0x517619668c7d5ce317 0x2b7c2fc744231b93af PrimorialRange.Certificate.prime_1168159859596039699 (by decide +kernel)

theorem ecpp_46 : Nat.Prime 0x8d2b69c9e4cbef6e6885b83b3 :=
  PrimorialRange.FastReplay.compact_sound 0x8d2b69c9e4cbef6e6885b83b3 0x0 0x7be58d5d1f45b901499c37783 0x6440c5e3d76ca06f208147911 0x60927fb4bf2efbd3fd 0x2ac0819886f3614cb7a0f6c07 0xc6a8c42981a6de734f72f9cd ecpp_47 (by decide +kernel)

theorem ecpp_45 : Nat.Prime 0x454c5289ad8450acbec81a5d441c71 :=
  PrimorialRange.FastReplay.compact_sound 0x454c5289ad8450acbec81a5d441c71 0x0 0x271d4e8663f0fa33d01815ac2a79f8 0x1ec39cd5fefbbf815dce2983d37d1 0x8d2b69c9e4cbef6e6885b83b3 0xad9c8467b6cc0017f6bb1f9ea1b5e 0x449bbb73e67d6fbb16bd099a8c128b ecpp_46 (by decide +kernel)

theorem ecpp_44 : Nat.Prime 0x52cb4c487d4d1a882b9dd47342165a14ca5 :=
  PrimorialRange.FastReplay.compact_sound 0x52cb4c487d4d1a882b9dd47342165a14ca5 0x0 0x4d88c7ab9596219789eaa7796556b1734ec 0x2d011e22c49264ad970343e0775654039a6 0x454c5289ad8450acbec81a5d441c71 0x1ac50c254dafafe626b3043bb717940069a 0x4b9d2045e6d911af97746f38ee697008da0 ecpp_45 (by decide +kernel)

end PrimorialRange.Index143
