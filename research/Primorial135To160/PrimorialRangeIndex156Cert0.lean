import PrimorialRangeFastReplay
import PrimorialRangeMoreTerminalPrimes

/-! Bounded-memory ECPP certificate data; shared checker attribution is retained. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Index156

theorem ecpp_55 : Nat.Prime 0x24bb8111c157f005d :=
  PrimorialRange.FastReplay.compact_sound 0x24bb8111c157f005d 0x0 0x1884ca60cc4a9c926 0x1fb08beacf5af5936 0x21ae71a445 0x1ef86073727786a6c 0x181955e84b93ada6d PrimorialRange.Certificate.prime_144660603973 (by decide +kernel)

theorem ecpp_54 : Nat.Prime 0x61583baafabe8b51c6709 :=
  PrimorialRange.FastReplay.compact_sound 0x61583baafabe8b51c6709 0x0 0x31d4702954d1733e03b83 0x564301d60554eb71cb64e 0x24bb8111c157f005d 0xd4af434569f31b3b47fd 0x41fdc5a5c26265fc02a9c ecpp_55 (by decide +kernel)

theorem ecpp_53 : Nat.Prime 0xfdc8140c00d3eecb7e78b57edb :=
  PrimorialRange.FastReplay.compact_sound 0xfdc8140c00d3eecb7e78b57edb 0x0 0xd60a9608bd493f0c5059faf617 0xfb48dde5e70c400802b93f02c2 0x61583baafabe8b51c6709 0xeb5b7079bf971275c51c06f48a 0xce1edff19cf5f3312b30566793 ecpp_54 (by decide +kernel)

theorem ecpp_52 : Nat.Prime 0x38b5191abe9f5b35142a90e3d83d25 :=
  PrimorialRange.FastReplay.compact_sound 0x38b5191abe9f5b35142a90e3d83d25 0x0 0x173b336ec22bf736872748bed5a701 0xac355576b44993328ccffbd8a94be 0xfdc8140c00d3eecb7e78b57edb 0x866ae62c6e8337028e9dc938854e9 0x93f3a160de4f9e9b092e25063fc9d ecpp_53 (by decide +kernel)

end PrimorialRange.Index156
