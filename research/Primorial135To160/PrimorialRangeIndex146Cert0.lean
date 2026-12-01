import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index146

theorem ecpp_51 : Nat.Prime 0x191b2cc5d00070256c77 :=
  PrimorialRange.FastReplay.compact_sound 0x191b2cc5d00070256c77 0x0 0x6801c50e819f38447c4 0x8c901da574697eebe31 0x1f42d5b4ef82f 0x10b982bcc489d6c2c3f8 0x685e3d031a298044448 PrimorialRange.Certificate.prime_549950619318319 (by decide +kernel)

theorem ecpp_50 : Nat.Prime 0x384a2ed03bec4de549576caf031 :=
  PrimorialRange.FastReplay.compact_sound 0x384a2ed03bec4de549576caf031 0x0 0x30c4a5f2c5eca9c171d72654bef 0x2f310e8cafde624d0d9d955e42a 0x191b2cc5d00070256c77 0x10b346fb5ce5d3e3a21bc1fef45 0x18f7b996e5768bfdff4ce56222c ecpp_51 (by decide +kernel)

theorem ecpp_49 : Nat.Prime 0x25e145493052dc2aa779714171235196ca16ed6a49 :=
  PrimorialRange.FastReplay.compact_sound 0x25e145493052dc2aa779714171235196ca16ed6a49 0x0 0x140faee0ff2fc01a928f731354a372cfe8459688c0 0xe4a9eb6542ab847a1ad86ddb1d2a4358adfd8bbf4 0x384a2ed03bec4de549576caf031 0x1c0f29d7662a6a328f049fbeb29ee71a5cce9ce66f 0x70b5b2dec3245044541a2bf85d5e6d77c169c4853 ecpp_50 (by decide +kernel)

theorem ecpp_48 : Nat.Prime 0x2067b6459c56e2587d44e397851fb589c761a4961599 :=
  PrimorialRange.FastReplay.compact_sound 0x2067b6459c56e2587d44e397851fb589c761a4961599 0x0 0x1cae1ef404f949e892b1e45df5e1007b481c81a9235b 0xcc27f675c5713785c928b43c1c3e3237c388bf572c4 0x25e145493052dc2aa779714171235196ca16ed6a49 0x1069132a91e5da08e2f279d98e333234eff364d480cd 0x8e3fa22faceafb770bff44d14bcaf06b655665a71a5 ecpp_49 (by decide +kernel)

end PrimorialRange.Index146
