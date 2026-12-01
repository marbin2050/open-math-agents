import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index141

theorem ecpp_41 : Nat.Prime 0x2aa92b2198b39e8bd :=
  PrimorialRange.FastReplay.compact_sound 0x2aa92b2198b39e8bd 0x0 0x1df96602365a76f1c 0x202c48ad6b01533ac 0x4593da131 0x81b9615eabd592f 0x1b88a111b830ea4d1 PrimorialRange.Certificate.prime_18677080369 (by decide +kernel)

theorem ecpp_40 : Nat.Prime 0x15cee490ecf9c5f8b730b398c50fb :=
  PrimorialRange.FastReplay.compact_sound 0x15cee490ecf9c5f8b730b398c50fb 0x0 0x158e6728519695f39721c54afa7ce 0x1473724d81e61bda541197b9ba8cc 0x2aa92b2198b39e8bd 0xdbb279d9eb03a4743ef41ac0a4c4 0x3280c289880517b17f41b18be429 ecpp_41 (by decide +kernel)

theorem ecpp_39 : Nat.Prime 0x274a7c636adfcfc908a211c888e02c32484303 :=
  PrimorialRange.FastReplay.compact_sound 0x274a7c636adfcfc908a211c888e02c32484303 0x0 0x1c5af62b15b490c604db16dec33e6505900cc1 0x923bcd762e68a3f3ac4bafdac149627f21ed3 0x15cee490ecf9c5f8b730b398c50fb 0xba44ac81faa9c617dd134ad3209885ac013db 0x1cce490c477bf55fd8ad934a5e16cad4201b73 ecpp_40 (by decide +kernel)

theorem ecpp_38 : Nat.Prime 0x49790336103be117170abc7057d6ce1d0641dc82601 :=
  PrimorialRange.FastReplay.compact_sound 0x49790336103be117170abc7057d6ce1d0641dc82601 0x49790336103be117170abc7057d6ce1d06414cf4601 0x135049e66c31c463ca750edd31e129b78fb3d2770ca 0x2da6945f3bb2c5102151f6cab4a26ab3e6d890471f4 0x274a7c636adfcfc908a211c888e02c32484303 0x19ed7ad94bae2c46b29d4842ebfc6101b95cca6c84 0x249cea13c3db11d8a8a0a3097de30430bca8dcb65d3 ecpp_39 (by decide +kernel)

end PrimorialRange.Index141
