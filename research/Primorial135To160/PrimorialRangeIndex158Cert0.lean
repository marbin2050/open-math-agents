import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index158

theorem ecpp_54 : Nat.Prime 0x4db4dba53f3115a6b1 :=
  PrimorialRange.FastReplay.compact_sound 0x4db4dba53f3115a6b1 0x0 0x2b00dae8d005c63af6 0xab9a9b5c48162cf55 0x3a97cfda621f9 0x2efd7add0d3176fe3e 0x183c8a834c7322f101 PrimorialRange.Certificate.prime_1030779226694137 (by decide +kernel)

theorem ecpp_53 : Nat.Prime 0x4375bbb3b5bb8830ea6e7399 :=
  PrimorialRange.FastReplay.compact_sound 0x4375bbb3b5bb8830ea6e7399 0x0 0x89044978bce3ae6e370c675 0x4339a0a0c4b2d8506f9e88b9 0x4db4dba53f3115a6b1 0x2a7989254c7f8ea38a1f9e1e 0x6d998d1959aac9deb2c3ed7 ecpp_54 (by decide +kernel)

theorem ecpp_52 : Nat.Prime 0xfbf48004af79050b81d96bffca26d3 :=
  PrimorialRange.FastReplay.compact_sound 0xfbf48004af79050b81d96bffca26d3 0x0 0xb86c184f35611e508c743e4f387ed1 0x35a95358c152ae494e02a5c7b5bc10 0x4375bbb3b5bb8830ea6e7399 0x12a9d0980cff7ba2099e53da0ef965 0xbaec22c1ad48ebc668503679aa04d4 ecpp_53 (by decide +kernel)

theorem ecpp_51 : Nat.Prime 0x8c949350815768fcd2496ec47e92df8f669c51 :=
  PrimorialRange.FastReplay.compact_sound 0x8c949350815768fcd2496ec47e92df8f669c51 0x0 0x2a36980dd1ee7d4ebfc451f9ba14cf197a4278 0x715039441a4ebf1bd1264518ae34f493c40d8a 0xfbf48004af79050b81d96bffca26d3 0x1a088d0ee88b7241c8208fc592b2e70797be22 0x1c7ef9e2e07698a68ca1ac67672637b1899dd5 ecpp_52 (by decide +kernel)

end PrimorialRange.Index158
