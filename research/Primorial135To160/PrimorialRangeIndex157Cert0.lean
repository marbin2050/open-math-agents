import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index157

theorem ecpp_54 : Nat.Prime 0x7ee056dc44a381834b :=
  PrimorialRange.FastReplay.compact_sound 0x7ee056dc44a381834b 0x0 0x2d511800587c194151 0x12af77fe15cb47b6f9 0x1b918bd77227 0x3736a1917afa2bdcd3 0x65589e7423a3c36b36 PrimorialRange.Certificate.prime_30311930360359 (by decide +kernel)

theorem ecpp_53 : Nat.Prime 0x4629d94b47a485c83ab88c489d :=
  PrimorialRange.FastReplay.compact_sound 0x4629d94b47a485c83ab88c489d 0x0 0x1c2f395742598b0f0e8da51957 0x1ccc73cf494c01f047f83b57bc 0x7ee056dc44a381834b 0xc71e8c3807b76aebaf9cc71d2 0x101970cc6708b80007eec3cbb3 ecpp_54 (by decide +kernel)

theorem ecpp_52 : Nat.Prime 0x19c4f59ce353f98a4d8e7291def0289 :=
  PrimorialRange.FastReplay.compact_sound 0x19c4f59ce353f98a4d8e7291def0289 0x0 0x18ae270c4c9c8b5a96178d9c751f5e3 0x1f40c775a25f6bb16a6865d2108b3 0x4629d94b47a485c83ab88c489d 0x138710fcf386e6837f0898bdfc4ba1c 0x5a9a453bbdab33b33e114712bfdc4e ecpp_53 (by decide +kernel)

theorem ecpp_51 : Nat.Prime 0x134bb1813ab59d4c0d1b4783981a50415cfe3 :=
  PrimorialRange.FastReplay.compact_sound 0x134bb1813ab59d4c0d1b4783981a50415cfe3 0x0 0xec547312b2527c18bb0ad7f42dc0c3dc6c5c 0xc3c165a0d3e5c0b324a8fc18c63b764340a6 0x19c4f59ce353f98a4d8e7291def0289 0xa01528edc12518fbaf1b34db72a16a6a1ff1 0x78a1eb7a833bed55329b64bfb035f3532149 ecpp_52 (by decide +kernel)

end PrimorialRange.Index157
