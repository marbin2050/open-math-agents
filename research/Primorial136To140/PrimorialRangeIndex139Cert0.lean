import PrimorialRangeTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index139

theorem ecpp_42 : Nat.Prime 0xbe73deaa0ed33cf5021ad9b :=
  PrimorialRange.ECPP.compact_sound 0xbe73deaa0ed33cf5021ad9b 0x0 0x674fac56b99b84a1f414544 0xb509727b58bc78261a893b8 0xdc6fa39bf132507 PrimorialRange.Certificate.prime_992755893807555847 (by decide +kernel)

theorem ecpp_41 : Nat.Prime 0x361f6d86d3b69632b87d04c0c9 :=
  PrimorialRange.ECPP.compact_sound 0x361f6d86d3b69632b87d04c0c9 0x0 0x35231335957fa2b4bc5d2a8750 0x46daedb9defb47b8555f83826 0xbe73deaa0ed33cf5021ad9b ecpp_42 (by decide +kernel)

theorem ecpp_40 : Nat.Prime 0x1658239d3aa4ea9d53f115403fa398568e6589 :=
  PrimorialRange.ECPP.compact_sound 0x1658239d3aa4ea9d53f115403fa398568e6589 0xbad35840ea09dcf83c2e5c531021e4f5e29ab 0x12532bbac54e97a7e0d875b3ab9d0e0d7d8913 0x113f920026c6cd254792300f6c101f933bb898 0x361f6d86d3b69632b87d04c0c9 ecpp_41 (by decide +kernel)

theorem ecpp_39 : Nat.Prime 0x6db779a021dd9925d6155d99ac144133105b768e55 :=
  PrimorialRange.ECPP.compact_sound 0x6db779a021dd9925d6155d99ac144133105b768e55 0x6db779a021dd9925d6155d99ac144133105b768e54 0x36f263fac9080b697b9e2169100dd27e21104eff4 0x58933e9eafa2ca163dd0ac4608fdaf99ab280a0165 0x1658239d3aa4ea9d53f115403fa398568e6589 ecpp_40 (by decide +kernel)

end PrimorialRange.Index139
