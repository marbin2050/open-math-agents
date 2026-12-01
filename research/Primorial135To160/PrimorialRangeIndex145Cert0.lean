import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index145

theorem ecpp_44 : Nat.Prime 0x516db50b112f6a919 :=
  PrimorialRange.FastReplay.compact_sound 0x516db50b112f6a919 0x0 0x1ddddc4d6421a3093 0x53033e2a5cec4e24 0x1a29f9495dd1 0x351afe6a2bd2e84d8 0x2c1fc56d9ad058667 PrimorialRange.Certificate.prime_28767578316241 (by decide +kernel)

theorem ecpp_43 : Nat.Prime 0x2405fc52367f4dbaee0fd933a72d781 :=
  PrimorialRange.FastReplay.compact_sound 0x2405fc52367f4dbaee0fd933a72d781 0x1 0xf33ce51d4363de3be270fb2324d056 0x148fa596057c1180c5092d77a5731d4 0x516db50b112f6a919 0x1b047d3da8df7a4c328be2e6bd621a1 0x35d6bb8e6f3294ebb679b50104296b ecpp_44 (by decide +kernel)

theorem ecpp_42 : Nat.Prime 0x6c28a443c019dccab9a564a9afd9ce5d10c8e45dd :=
  PrimorialRange.FastReplay.compact_sound 0x6c28a443c019dccab9a564a9afd9ce5d10c8e45dd 0x1 0x122f70c6e3cfccd64e92d9a353a43ad3dd7ce2ca6 0x36061068b551087ee7c4cf6a2921a9ac62e621168 0x2405fc52367f4dbaee0fd933a72d781 0x511e7b32d01365980b3c0b7f43e35ac5cc96ab466 0x30c18e7622f8a07d26a93fddaec14ad909bb192de ecpp_43 (by decide +kernel)

theorem ecpp_41 : Nat.Prime 0x510b780df02aa10c3b99692838d6ca7d0b1c7dee48ca1 :=
  PrimorialRange.FastReplay.compact_sound 0x510b780df02aa10c3b99692838d6ca7d0b1c7dee48ca1 0x0 0xd1d5fa6ad0a3c4d370fd1cece204c5ec97ef86f4d6b3 0x1e328438ac660cbac13b641e9bf2f4d026361c5569abd 0x6c28a443c019dccab9a564a9afd9ce5d10c8e45dd 0x39bf78a96a84d5afa4762b30df948d3252e3316311928 0x131a489e7d45fc157e9ad9ed8de24eeafe70f233aa09c ecpp_42 (by decide +kernel)

end PrimorialRange.Index145
