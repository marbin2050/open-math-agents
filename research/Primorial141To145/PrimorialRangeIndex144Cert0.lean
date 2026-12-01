import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index144

theorem ecpp_43 : Nat.Prime 0x101f4d28f9cd8cf9b :=
  PrimorialRange.FastReplay.compact_sound 0x101f4d28f9cd8cf9b 0x0 0x15ea2e689f1b9cac 0x59e4da2a58db7f73 0x12d00ef0517 0xa2c8f9a15e49eddd 0x9445a8da2eb40e37 PrimorialRange.Certificate.prime_1292800820503 (by decide +kernel)

theorem ecpp_42 : Nat.Prime 0x12f7aa763c5a04dff53ddd3f031d :=
  PrimorialRange.FastReplay.compact_sound 0x12f7aa763c5a04dff53ddd3f031d 0x0 0x87d776f03ef644468a57e8338c5 0xa63ab780803077fbfcd8976417c 0x101f4d28f9cd8cf9b 0x12bdcf2a116a93077a3c6ad3d431 0x12958436a8e2fd4b9bd844c35c0f ecpp_43 (by decide +kernel)

theorem ecpp_41 : Nat.Prime 0x17f54fbf449be4fcfc06290c6a3c3a26ed :=
  PrimorialRange.FastReplay.compact_sound 0x17f54fbf449be4fcfc06290c6a3c3a26ed 0x1 0x3a15b29f9d75bad90aaae96f4ff042c82 0xfa8fd07fb243bed01df021ed813b4f8eb 0x12f7aa763c5a04dff53ddd3f031d 0x11f7fbcf7374ebbdbd049ec94fad2b9d32 0xf01b42ca94abddd4775f68a93660262f1 ecpp_42 (by decide +kernel)

theorem ecpp_40 : Nat.Prime 0x1530c57279308d5f701b3cd6d95c2b2009716d39c3d :=
  PrimorialRange.FastReplay.compact_sound 0x1530c57279308d5f701b3cd6d95c2b2009716d39c3d 0x2096c25bdf000000 0xa66c5af5663c1d0c40b5875e9454b41928b9634c88 0xfd4cebc83113a55f3e10e246b18581af6957c0c43c 0x17f54fbf449be4fcfc06290c6a3c3a26ed 0x110b1d5c5aba8d96cb484687ed29f225e303725a7d5 0x9cb94d649d55464ae41fd1c916f0fb3cc618a97e52 ecpp_41 (by decide +kernel)

end PrimorialRange.Index144
