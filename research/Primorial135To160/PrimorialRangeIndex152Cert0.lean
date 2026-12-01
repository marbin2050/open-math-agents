import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index152

theorem ecpp_63 : Nat.Prime 0x4361e977a91c9cf6c65 :=
  PrimorialRange.FastReplay.compact_sound 0x4361e977a91c9cf6c65 0x0 0x1d93213e9aa61d4502b 0x29f228de86913e61839 0x5aa02aece371 0x1298aa416d2a689ba2c 0x1f945a250a372590657 PrimorialRange.Certificate.prime_99643961434993 (by decide +kernel)

theorem ecpp_62 : Nat.Prime 0x20603e4d89a7d683cf5b07a3b1 :=
  PrimorialRange.FastReplay.compact_sound 0x20603e4d89a7d683cf5b07a3b1 0x0 0xec12a6da84943dd317684e3ae 0xa5ea3933d32082b71c9ff611a 0x4361e977a91c9cf6c65 0x265f1a6edc094a177a7ed9a59 0x4b803428094b5eb211130ab92 ecpp_63 (by decide +kernel)

theorem ecpp_61 : Nat.Prime 0x20603e4d89a7d48756f25a730c5 :=
  PrimorialRange.FastReplay.compact_sound 0x20603e4d89a7d48756f25a730c5 0x0 0x1b64ae089849a383a831ae5fa2c 0x86580bb96c803b83b11c46f0d0 0x20603e4d89a7d683cf5b07a3b1 0x16c877b1d2a5829820bd82051ba 0x5cd17d5b102d8ec42bc1684faa ecpp_62 (by decide +kernel)

theorem ecpp_60 : Nat.Prime 0x8d920170feac84ebd41f94e22e51c1b9287 :=
  PrimorialRange.FastReplay.compact_sound 0x8d920170feac84ebd41f94e22e51c1b9287 0x8d920170feac84ebd41f94e20c14abb9287 0x119ebb2dfc403ae456ec666bc0d680a7c74 0x8945311ebb953125a9233512e442683611a 0x20603e4d89a7d48756f25a730c5 0x45313da418a63064f2011026e4444569079 0x8c08d358fc5ddf9ea237a7895ef611b850 ecpp_61 (by decide +kernel)

end PrimorialRange.Index152
