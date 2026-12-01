import PrimorialRangeTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index140

theorem ecpp_41 : Nat.Prime 0x346a0d42344ef937b82009 :=
  PrimorialRange.ECPP.compact_sound 0x346a0d42344ef937b82009 0x18c2fa7edce29a0a3c100c 0x1f18b00deb85dbc4fcc393 0x1d4101b021936905cd8f2b 0x1addc69bf3f296bd PrimorialRange.Certificate.prime_1935921787954173629 (by decide +kernel)

theorem ecpp_40 : Nat.Prime 0x2968e93b5c29454fa5d074681bfb37d :=
  PrimorialRange.ECPP.compact_sound 0x2968e93b5c29454fa5d074681bfb37d 0x2968e93b5c29454fa5d074681bfb37c 0x66a50868dff05f17dd75b7818a3c1c 0x13bba3bc813347f3d75abd8b8a1560c 0x346a0d42344ef937b82009 ecpp_41 (by decide +kernel)

theorem ecpp_39 : Nat.Prime 0x2745f0b692105b495bd9c3be0d7cd8d77c8449 :=
  PrimorialRange.ECPP.compact_sound 0x2745f0b692105b495bd9c3be0d7cd8d77c8449 0x0 0xefd3ea8b54ddf8f2ff155d140e916688452c0 0x148aa2079d77f3799d345833e804bf37b7ee9f 0x2968e93b5c29454fa5d074681bfb37d ecpp_40 (by decide +kernel)

theorem ecpp_38 : Nat.Prime 0x3ebd9eab952f515fe7ec4a44cbdf68f81ab1b8dbe2d56d :=
  PrimorialRange.ECPP.compact_sound 0x3ebd9eab952f515fe7ec4a44cbdf68f81ab1b8dbe2d56d 0x0 0x1ecfdae4501469460cad12006818895c65debc1d94e9b0 0x3b26e647ddb61b2513832b04a0fc0f4db9ae139c62ca14 0x2745f0b692105b495bd9c3be0d7cd8d77c8449 ecpp_39 (by decide +kernel)

end PrimorialRange.Index140
