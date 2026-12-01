import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index155

theorem ecpp_57 : Nat.Prime 0x135f4a97762f5561d84d :=
  PrimorialRange.FastReplay.compact_sound 0x135f4a97762f5561d84d 0x0 0xda45b016a05e4bf46e0 0x109789f273c91d735f1d 0x611283d4d88b505 0x801190d7b238c852d6b 0x3a4eba18a0f755976bc PrimorialRange.Certificate.prime_437174882590569733 (by decide +kernel)

theorem ecpp_56 : Nat.Prime 0x11b9df29685784d8e7fa5fa4a1 :=
  PrimorialRange.FastReplay.compact_sound 0x11b9df29685784d8e7fa5fa4a1 0x0 0x26b4399d981229cce939db5d7 0x7c3dbd343aa6d1842edf0de0c 0x135f4a97762f5561d84d 0x7549bdb8197538edc020f306f 0x40adeb57b1ac212a53d6ae56a ecpp_57 (by decide +kernel)

theorem ecpp_55 : Nat.Prime 0x9fec37f725579beb3c0e4ba882768b1b8c2b9 :=
  PrimorialRange.FastReplay.compact_sound 0x9fec37f725579beb3c0e4ba882768b1b8c2b9 0x0 0x99e95664340283987931a2182d08b0585ed36 0x144b8dc55887324cc98c24fc110a45ff21da0 0x11b9df29685784d8e7fa5fa4a1 0x34f08ca0861ff7b93b31a3f69c45bd81db002 0x62cc9566a2bd8224c715705718b8f6696f030 ecpp_56 (by decide +kernel)

theorem ecpp_54 : Nat.Prime 0xebd55437d16d45c9d0bc7ea2eab7f1c4104b3c959 :=
  PrimorialRange.FastReplay.compact_sound 0xebd55437d16d45c9d0bc7ea2eab7f1c4104b3c959 0x860f425c59a1d83f871dc5bf65abc3dee90f14a25 0x4f10e9a9565ffcac06b00c5c78e121d3f2c2550d6 0x56df61a278ebea0d078f348f48fc5ac78936c47ed 0x9fec37f725579beb3c0e4ba882768b1b8c2b9 0xd263cfc0f37a6a673e54d06a0974e64ac67c3298c 0xad0db3b34c36d1e766f3f2a747c8b8e18bfd7b37 ecpp_55 (by decide +kernel)

end PrimorialRange.Index155
