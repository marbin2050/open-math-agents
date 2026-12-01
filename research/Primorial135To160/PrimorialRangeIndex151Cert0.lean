import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index151

theorem ecpp_55 : Nat.Prime 0xaf7a5edace19065bf :=
  PrimorialRange.FastReplay.compact_sound 0xaf7a5edace19065bf 0x0 0x62149c3eede18d66c 0x20d9a0577d0500b21 0x1697a1c1d7 0x5afd14bd4e6bca689 0x15d5f2c75b1172e9d PrimorialRange.Certificate.prime_97033241047 (by decide +kernel)

theorem ecpp_54 : Nat.Prime 0x1dda3f451acd2b4b12460a483 :=
  PrimorialRange.FastReplay.compact_sound 0x1dda3f451acd2b4b12460a483 0x0 0xa81c7be8504df432bb1d02 0x19d56b84677cec6095884c06d 0xaf7a5edace19065bf 0x18963ab16b042b0e7496094dc 0x14706e680be9233b44dd46851 ecpp_55 (by decide +kernel)

theorem ecpp_53 : Nat.Prime 0x144102cd329f136d0fb0a9055d87 :=
  PrimorialRange.FastReplay.compact_sound 0x144102cd329f136d0fb0a9055d87 0x0 0x820c5f76dfba401ebd368d04d7c 0x1082208c5a087868476ed667a0e4 0x1dda3f451acd2b4b12460a483 0xfb97d4a2c510f6bbdd190b46528 0x7cc3be496aa792199ecbe24998b ecpp_54 (by decide +kernel)

theorem ecpp_52 : Nat.Prime 0x3a9cccc18ef779ebfeb7681832e6f7154f :=
  PrimorialRange.FastReplay.compact_sound 0x3a9cccc18ef779ebfeb7681832e6f7154f 0x0 0x217310923f6f33b1dd332d47c1d87d16d8 0x30bcba1e44e04015310479d405498fa965 0x144102cd329f136d0fb0a9055d87 0x1bdbf0c0d3448d1d071c5560e4067f51f7 0x381edbba89d07da523ea3b8c9b9383f35a ecpp_53 (by decide +kernel)

end PrimorialRange.Index151
