import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index159

theorem ecpp_48 : Nat.Prime 0x3a245f4068d13bf0f07b :=
  PrimorialRange.FastReplay.compact_sound 0x3a245f4068d13bf0f07b 0x0 0x1732834887e667beaf35 0x1b6b006fc597299f72db 0x21287a86629f 0x1ac18ca07498f65a6372 0x59594e8d2e42173a23 PrimorialRange.Certificate.prime_36457738035871 (by decide +kernel)

theorem ecpp_47 : Nat.Prime 0x450b311c7c888c9b581c6d :=
  PrimorialRange.FastReplay.compact_sound 0x450b311c7c888c9b581c6d 0x0 0x40205b86487253e1ee9b8d 0x99009bf0204d4511afe9e 0x3a245f4068d13bf0f07b 0x28ea3010e180535293075d 0x1cd3dac52be9ebf8e89640 ecpp_48 (by decide +kernel)

theorem ecpp_46 : Nat.Prime 0x352712847bbacbf37ba30c7b4464a93a5d :=
  PrimorialRange.FastReplay.compact_sound 0x352712847bbacbf37ba30c7b4464a93a5d 0x0 0x2091e84b4066394890526faec8ec9aadfa 0x1cf2c45693df8fbc2793a5dabeef4fda38 0x450b311c7c888c9b581c6d 0x27d1dda9f8b1d20a114df25218b09f11c4 0x1355776976381980ce9a14ccb26d252c15 ecpp_47 (by decide +kernel)

theorem ecpp_45 : Nat.Prime 0x235f4ea05b7740b3dd085086393a5f7d7ec6a2ce1fcd :=
  PrimorialRange.FastReplay.compact_sound 0x235f4ea05b7740b3dd085086393a5f7d7ec6a2ce1fcd 0x0 0x2010fa6eca0d3664319f8aff1df2ee9d4f42f213df5d 0x11e6e96a7c2996ccb3940dacd602737658ba5867415f 0x352712847bbacbf37ba30c7b4464a93a5d 0x1a33a289bf0300853b6e748959cc6ca8cfaf950a765f 0xe0d529b09123f7a199d082ca25c97071dfc52e48eed ecpp_46 (by decide +kernel)

end PrimorialRange.Index159
