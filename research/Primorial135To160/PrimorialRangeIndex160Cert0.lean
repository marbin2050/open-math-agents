import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index160

theorem ecpp_52 : Nat.Prime 0x2e677921a5e2c45ed :=
  PrimorialRange.FastReplay.compact_sound 0x2e677921a5e2c45ed 0x0 0xf7d4f7e1b7d88a23 0x4459afcff709a262 0x5d7397c731 0x2192d3e78300da25f 0x11341fc8d9b99a713 PrimorialRange.Certificate.prime_401371285297 (by decide +kernel)

theorem ecpp_51 : Nat.Prime 0x227930ff12f9aca01c7565 :=
  PrimorialRange.FastReplay.compact_sound 0x227930ff12f9aca01c7565 0x0 0x2074d0bf1aeed04cd98c0c 0x1bdf9a3b479835470535b4 0x2e677921a5e2c45ed 0x8e5b3645550cdc9cfe8f1 0xa65e4ca7965c6ffae6fba ecpp_52 (by decide +kernel)

theorem ecpp_50 : Nat.Prime 0x8fdb6cf71be5f19e0b39fb3611 :=
  PrimorialRange.FastReplay.compact_sound 0x8fdb6cf71be5f19e0b39fb3611 0x0 0x7830754b6a85aad42f8bb1a2b1 0x41cd211a409af93e65b2e1dde4 0x227930ff12f9aca01c7565 0x38ae0a4ce4630f326c57569a42 0x79b491fedaaf105b3b35cae4c1 ecpp_51 (by decide +kernel)

theorem ecpp_49 : Nat.Prime 0x260178678ece3f3a82dca2eeb7dbeca2437e195 :=
  PrimorialRange.FastReplay.compact_sound 0x260178678ece3f3a82dca2eeb7dbeca2437e195 0x260178678ece3f3a82dca2eeb7dbeca2437e194 0x221a3c1d565efb1bcc1faaf6eaf96d4af863716 0x2048cea6f2ce3c56314d10e5d0ef728095df013 0x8fdb6cf71be5f19e0b39fb3611 0x9805e19e3b38fcea0b728bbadf6fb2890df865 0x23fe62dcd517c6546c1796945b1d622e78fc30 ecpp_50 (by decide +kernel)

end PrimorialRange.Index160
