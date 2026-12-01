import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index150

theorem ecpp_45 : Nat.Prime 0x4ee1b868977c1ffaa41 :=
  PrimorialRange.FastReplay.compact_sound 0x4ee1b868977c1ffaa41 0x0 0x48548cda8a0a167f7b7 0x2ba053630d27f43be96 0x9a8015e0ff5 0x1db4d6b671181c7d53d 0x3d0d3e9f84087647f74 PrimorialRange.Certificate.prime_10617182097397 (by decide +kernel)

theorem ecpp_44 : Nat.Prime 0x10a96a2a28b9b25485b586c98e9a051 :=
  PrimorialRange.FastReplay.compact_sound 0x10a96a2a28b9b25485b586c98e9a051 0x0 0x565e018d160812ded1a8d46b831e5f 0xdbef03a0065f2d307cdf1f4257734a 0x4ee1b868977c1ffaa41 0x4efd39ab6bbc30f8fe9ef0c502da2b 0xe7b125549b64b66866606549748f9b ecpp_45 (by decide +kernel)

theorem ecpp_43 : Nat.Prime 0x990b20179e732df42b6fa5eebdb23c40cb :=
  PrimorialRange.FastReplay.compact_sound 0x990b20179e732df42b6fa5eebdb23c40cb 0x0 0x90cbbd051365943345566b99837d0451ae 0x16e86cd3419c0ba8b6632f9c3d34147b8 0x10a96a2a28b9b25485b586c98e9a051 0x5d52b23d48727e886c7a207bc25f852f1c 0x914c44086138486825724bba04212b8e2a ecpp_44 (by decide +kernel)

theorem ecpp_42 : Nat.Prime 0x3023220602570e7aaf5a47024768b1502ce3ddf1d :=
  PrimorialRange.FastReplay.compact_sound 0x3023220602570e7aaf5a47024768b1502ce3ddf1d 0x0 0x2b582b8d843f3d3fbf17296dfac9d1d63b79061d1 0x16ad97e7fd08eb01e6fc8bae08fc6022d7ea40ffe 0x990b20179e732df42b6fa5eebdb23c40cb 0x18f5c5ca3a1a2d6f05971b5683d77862761756a35 0x2c10ccd43db465b484bffd36961e5c02df55ccd5b ecpp_43 (by decide +kernel)

end PrimorialRange.Index150
