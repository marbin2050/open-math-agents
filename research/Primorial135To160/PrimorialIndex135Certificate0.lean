import PrimorialIndex135Verifier

/-! Kernel replay of PARI ECPP data for Q135 + 693347.
Checker attribution and license: PrimorialIndex135Verifier.lean.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0

namespace PrimorialIndex135

theorem prime_2 : Nat.Prime 2 := by norm_num

theorem prime_3 : Nat.Prime 3 := by norm_num

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem prime_523 : Nat.Prime 523 := by norm_num

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem prime_193 : Nat.Prime 193 := by norm_num

theorem prime_139 : Nat.Prime 139 := by norm_num

theorem prime_11677 : Nat.Prime 11677 :=
  PfA38771.pock_of 11677 1 2 14 [(2, 2), (3, 1), (7, 1), (139, 1)] ⟨prime_2, prime_3, prime_7, prime_139, trivial⟩ (by decide +kernel)

theorem prime_81131797 : Nat.Prime 81131797 :=
  PfA38771.pock_of 81131797 1 2 27 [(2, 2), (3, 2), (193, 1), (11677, 1)] ⟨prime_2, prime_3, prime_193, prime_11677, trivial⟩ (by decide +kernel)

theorem prime_811317971 : Nat.Prime 811317971 :=
  PfA38771.pock_of 811317971 1 10 30 [(2, 1), (5, 1), (81131797, 1)] ⟨prime_2, prime_5, prime_81131797, trivial⟩ (by decide +kernel)

theorem prime_17821410550987 : Nat.Prime 17821410550987 :=
  PfA38771.pock_of 17821410550987 1 3 45 [(2, 1), (3, 1), (7, 1), (523, 1), (811317971, 1)] ⟨prime_2, prime_3, prime_7, prime_523, prime_811317971, trivial⟩ (by decide +kernel)

theorem certificate_49 : Nat.Prime 0x1d35cfdea2aa1fbf853249 :=
  Hex.ECPP.compact_sound 0x1d35cfdea2aa1fbf853249 0x0 0x13bbbfb5bbff6b9f170399 0x93053ec6223d5124bcb08 0x10355ed864cb prime_17821410550987 (by decide +kernel)

theorem certificate_48 : Nat.Prime 0x83ae9f2f1dd6e1b2bc08091b9f1459 :=
  Hex.ECPP.compact_sound 0x83ae9f2f1dd6e1b2bc08091b9f1459 0x0 0x5942d6c31cd7fa0123a7cec4e88678 0x17821c254aa8f750223228078686db 0x1d35cfdea2aa1fbf853249 certificate_49 (by decide +kernel)

theorem certificate_47 : Nat.Prime 0x7625bc729615bb9fe9d4b5e6483627871 :=
  Hex.ECPP.compact_sound 0x7625bc729615bb9fe9d4b5e6483627871 0x0 0x23568c76491cee5452526e96392d0da6f 0x2330c0d6b57e436c1e205a7959c7f7b11 0x83ae9f2f1dd6e1b2bc08091b9f1459 certificate_48 (by decide +kernel)

theorem certificate_46 : Nat.Prime 0x4aac57bbf825da66d0e4db584276592635781 :=
  Hex.ECPP.compact_sound 0x4aac57bbf825da66d0e4db584276592635781 0x0 0x346a2b4d2981257ea382234cb943192bc14e5 0x31276ef3f8c9ff0ad2535fbeaab45017155e9 0x7625bc729615bb9fe9d4b5e6483627871 certificate_47 (by decide +kernel)

theorem certificate_45 : Nat.Prime 0xd8d1887df7f368b4a8682eeb1aa247da8fcaa2d3 :=
  Hex.ECPP.compact_sound 0xd8d1887df7f368b4a8682eeb1aa247da8fcaa2d3 0x0 0x475385c42811bb67b1c52d3c80ea68bc7b535e00 0xa54ba8f64eb7d444c13ffc0aa8844cacfc6e1888 0x4aac57bbf825da66d0e4db584276592635781 certificate_46 (by decide +kernel)

theorem certificate_44 : Nat.Prime 0x218aa0233bce14c46d47c06e075df5f617aadde95cd1fd :=
  Hex.ECPP.compact_sound 0x218aa0233bce14c46d47c06e075df5f617aadde95cd1fd 0x0 0xe7bdb993cdb09e7bab09e29db636073e94eebe73a1b9c 0x2a5f0610ef8cd9c6bb4201bace4bd2c8687b090eb17eb 0xd8d1887df7f368b4a8682eeb1aa247da8fcaa2d3 certificate_45 (by decide +kernel)

theorem certificate_43 : Nat.Prime 0x3cae6f1e3e1e208a2d44231e005fb44094da99c65dddbf3fa9 :=
  Hex.ECPP.compact_sound 0x3cae6f1e3e1e208a2d44231e005fb44094da99c65dddbf3fa9 0x0 0x4a976ecbbc47b1846ba093d1942034117ce0695d3637844c9 0x588982e1747ea980f0d60dae667f1e52b0a41adcdd2114ccd 0x218aa0233bce14c46d47c06e075df5f617aadde95cd1fd certificate_44 (by decide +kernel)

theorem certificate_42 : Nat.Prime 0x2d234cbdc1facefa686dd813380ffd04906f03538ce832da7ecaacb :=
  Hex.ECPP.compact_sound 0x2d234cbdc1facefa686dd813380ffd04906f03538ce832da7ecaacb 0x2d234cbdc1facefa686dd813380ffd04906f03538ce832da4d84728 0x7b22cae9161d21c8d0fee38640ee111365e458c565d53401f25e24 0x866aceffc7e15c5580aa41ddac72ecc0158a1b701c870a8124bbe 0x3cae6f1e3e1e208a2d44231e005fb44094da99c65dddbf3fa9 certificate_43 (by decide +kernel)

theorem certificate_41 : Nat.Prime 0xe1b07fb4c9e60ae40a253860185548af1d5aab844b2f936546dbce5 :=
  Hex.ECPP.compact_sound 0xe1b07fb4c9e60ae40a253860185548af1d5aab844b2f936546dbce5 0x630e0a8fae999b9c40c9dd7f9e93bb58a9826bb9c8ef5a1b226a8e7 0xa683bfbe666b5ea267a6dcfc943711595c23b3b95bdae2ef134570e 0xd532ec11b2bda4eff7b6a77d1afa378898b4fd32f4dfb99f02ee911 0x2d234cbdc1facefa686dd813380ffd04906f03538ce832da7ecaacb certificate_42 (by decide +kernel)

theorem certificate_40 : Nat.Prime 0x1cd54a95d8bc8d877b0afff1bed5bffb5387864ef6ae03b5de1c2799301c149 :=
  Hex.ECPP.compact_sound 0x1cd54a95d8bc8d877b0afff1bed5bffb5387864ef6ae03b5de1c2799301c149 0x1 0x55a5f55713f3e614ef67568509a16dd63f8dc596ee021df1453a21063815ac 0x134fb7136a7f4c380c8f83840668b11af7c691502b372782b8db3cfb3f6fc04 0xe1b07fb4c9e60ae40a253860185548af1d5aab844b2f936546dbce5 certificate_41 (by decide +kernel)

end PrimorialIndex135
