import PrimorialRangeTerminalPrimes

/-! Additional terminal Pocklington certificates for indices141 through160.
The first packet's terminal proofs and the single shared checker are reused.
-/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Certificate

theorem prime_73 : Nat.Prime 73 := by norm_num

theorem prime_1451 : Nat.Prime 1451 :=
  PrimorialRange.Pocklington.pock_of 1451 1 2 11 [(2, 1), (5, 2), (29, 1)] ⟨prime_2, prime_5, prime_29, trivial⟩ (by decide +kernel)

theorem prime_2903 : Nat.Prime 2903 :=
  PrimorialRange.Pocklington.pock_of 2903 1 5 12 [(2, 1), (1451, 1)] ⟨prime_2, prime_1451, trivial⟩ (by decide +kernel)

theorem prime_17419 : Nat.Prime 17419 :=
  PrimorialRange.Pocklington.pock_of 17419 1 3 15 [(2, 1), (3, 1), (2903, 1)] ⟨prime_2, prime_3, prime_2903, trivial⟩ (by decide +kernel)

theorem prime_1776739 : Nat.Prime 1776739 :=
  PrimorialRange.Pocklington.pock_of 1776739 1 2 21 [(2, 1), (3, 1), (17, 1), (17419, 1)] ⟨prime_2, prime_3, prime_17, prime_17419, trivial⟩ (by decide +kernel)

theorem prime_18677080369 : Nat.Prime 18677080369 :=
  PrimorialRange.Pocklington.pock_of 18677080369 1 7 35 [(2, 4), (3, 2), (73, 1), (1776739, 1)] ⟨prime_2, prime_3, prime_73, prime_1776739, trivial⟩ (by decide +kernel)

theorem prime_191 : Nat.Prime 191 := by norm_num

theorem prime_277 : Nat.Prime 277 := by norm_num

theorem prime_947 : Nat.Prime 947 := by norm_num

theorem prime_677 : Nat.Prime 677 := by norm_num

theorem prime_5179051 : Nat.Prime 5179051 :=
  PrimorialRange.Pocklington.pock_of 5179051 1 2 23 [(2, 1), (3, 2), (5, 2), (17, 1), (677, 1)] ⟨prime_2, prime_3, prime_5, prime_17, prime_677, trivial⟩ (by decide +kernel)

theorem prime_4577326416892285561 : Nat.Prime 4577326416892285561 :=
  PrimorialRange.Pocklington.pock_of 4577326416892285561 1 13 62 [(2, 3), (3, 2), (5, 1), (7, 2), (191, 1), (277, 1), (947, 1), (5179051, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_191, prime_277, prime_947, prime_5179051, trivial⟩ (by decide +kernel)

theorem prime_1277 : Nat.Prime 1277 :=
  PrimorialRange.Pocklington.pock_of 1277 1 2 11 [(2, 2), (11, 1), (29, 1)] ⟨prime_2, prime_11, prime_29, trivial⟩ (by decide +kernel)

theorem prime_383101 : Nat.Prime 383101 :=
  PrimorialRange.Pocklington.pock_of 383101 1 7 19 [(2, 2), (3, 1), (5, 2), (1277, 1)] ⟨prime_2, prime_3, prime_5, prime_1277, trivial⟩ (by decide +kernel)

theorem prime_2298607 : Nat.Prime 2298607 :=
  PrimorialRange.Pocklington.pock_of 2298607 1 3 22 [(2, 1), (3, 1), (383101, 1)] ⟨prime_2, prime_3, prime_383101, trivial⟩ (by decide +kernel)

theorem prime_443 : Nat.Prime 443 := by norm_num

theorem prime_2969 : Nat.Prime 2969 :=
  PrimorialRange.Pocklington.pock_of 2969 1 3 12 [(2, 3), (7, 1), (53, 1)] ⟨prime_2, prime_7, prime_53, trivial⟩ (by decide +kernel)

theorem prime_149 : Nat.Prime 149 := by norm_num

theorem prime_2683 : Nat.Prime 2683 :=
  PrimorialRange.Pocklington.pock_of 2683 1 2 12 [(2, 1), (3, 2), (149, 1)] ⟨prime_2, prime_3, prime_149, trivial⟩ (by decide +kernel)

theorem prime_10733 : Nat.Prime 10733 :=
  PrimorialRange.Pocklington.pock_of 10733 1 2 14 [(2, 2), (2683, 1)] ⟨prime_2, prime_2683, trivial⟩ (by decide +kernel)

theorem prime_28233521423 : Nat.Prime 28233521423 :=
  PrimorialRange.Pocklington.pock_of 28233521423 1 5 35 [(2, 1), (443, 1), (2969, 1), (10733, 1)] ⟨prime_2, prime_443, prime_2969, prime_10733, trivial⟩ (by decide +kernel)

theorem prime_1168159859596039699 : Nat.Prime 1168159859596039699 :=
  PrimorialRange.Pocklington.pock_of 1168159859596039699 1 2 61 [(2, 1), (3, 2), (2298607, 1), (28233521423, 1)] ⟨prime_2, prime_3, prime_2298607, prime_28233521423, trivial⟩ (by decide +kernel)

theorem prime_70627 : Nat.Prime 70627 :=
  PrimorialRange.Pocklington.pock_of 70627 1 7 17 [(2, 1), (3, 1), (79, 1), (149, 1)] ⟨prime_2, prime_3, prime_79, prime_149, trivial⟩ (by decide +kernel)

theorem prime_89 : Nat.Prime 89 := by norm_num

theorem prime_197 : Nat.Prime 197 := by norm_num

theorem prime_105199 : Nat.Prime 105199 :=
  PrimorialRange.Pocklington.pock_of 105199 1 6 17 [(2, 1), (3, 1), (89, 1), (197, 1)] ⟨prime_2, prime_3, prime_89, prime_197, trivial⟩ (by decide +kernel)

theorem prime_1292800820503 : Nat.Prime 1292800820503 :=
  PrimorialRange.Pocklington.pock_of 1292800820503 1 3 41 [(2, 1), (3, 1), (29, 1), (70627, 1), (105199, 1)] ⟨prime_2, prime_3, prime_29, prime_70627, prime_105199, trivial⟩ (by decide +kernel)

theorem prime_659 : Nat.Prime 659 := by norm_num

theorem prime_809 : Nat.Prime 809 := by norm_num

theorem prime_1171 : Nat.Prime 1171 :=
  PrimorialRange.Pocklington.pock_of 1171 1 2 11 [(2, 1), (3, 2), (5, 1), (13, 1)] ⟨prime_2, prime_3, prime_5, prime_13, trivial⟩ (by decide +kernel)

theorem prime_181889089 : Nat.Prime 181889089 :=
  PrimorialRange.Pocklington.pock_of 181889089 1 13 28 [(2, 6), (3, 1), (809, 1), (1171, 1)] ⟨prime_2, prime_3, prime_809, prime_1171, trivial⟩ (by decide +kernel)

theorem prime_28767578316241 : Nat.Prime 28767578316241 :=
  PrimorialRange.Pocklington.pock_of 28767578316241 1 13 45 [(2, 4), (3, 1), (5, 1), (659, 1), (181889089, 1)] ⟨prime_2, prime_3, prime_5, prime_659, prime_181889089, trivial⟩ (by decide +kernel)

theorem prime_137 : Nat.Prime 137 := by norm_num

theorem prime_101 : Nat.Prime 101 := by norm_num

theorem prime_9091 : Nat.Prime 9091 :=
  PrimorialRange.Pocklington.pock_of 9091 1 3 14 [(2, 1), (3, 2), (5, 1), (101, 1)] ⟨prime_2, prime_3, prime_5, prime_101, trivial⟩ (by decide +kernel)

theorem prime_54547 : Nat.Prime 54547 :=
  PrimorialRange.Pocklington.pock_of 54547 1 3 16 [(2, 1), (3, 1), (9091, 1)] ⟨prime_2, prime_3, prime_9091, trivial⟩ (by decide +kernel)

theorem prime_131 : Nat.Prime 131 := by norm_num

theorem prime_3407 : Nat.Prime 3407 :=
  PrimorialRange.Pocklington.pock_of 3407 1 5 12 [(2, 1), (13, 1), (131, 1)] ⟨prime_2, prime_13, prime_131, trivial⟩ (by decide +kernel)

theorem prime_68141 : Nat.Prime 68141 :=
  PrimorialRange.Pocklington.pock_of 68141 1 3 17 [(2, 2), (5, 1), (3407, 1)] ⟨prime_2, prime_5, prime_3407, trivial⟩ (by decide +kernel)

theorem prime_74337742541 : Nat.Prime 74337742541 :=
  PrimorialRange.Pocklington.pock_of 74337742541 1 2 37 [(2, 2), (5, 1), (54547, 1), (68141, 1)] ⟨prime_2, prime_5, prime_54547, prime_68141, trivial⟩ (by decide +kernel)

theorem prime_549950619318319 : Nat.Prime 549950619318319 :=
  PrimorialRange.Pocklington.pock_of 549950619318319 1 3 49 [(2, 1), (3, 3), (137, 1), (74337742541, 1)] ⟨prime_2, prime_3, prime_137, prime_74337742541, trivial⟩ (by decide +kernel)

theorem prime_41 : Nat.Prime 41 := by norm_num

theorem prime_5407 : Nat.Prime 5407 :=
  PrimorialRange.Pocklington.pock_of 5407 1 3 13 [(2, 1), (3, 1), (17, 1), (53, 1)] ⟨prime_2, prime_3, prime_17, prime_53, trivial⟩ (by decide +kernel)

theorem prime_19699 : Nat.Prime 19699 :=
  PrimorialRange.Pocklington.pock_of 19699 1 7 15 [(2, 1), (3, 1), (7, 2), (67, 1)] ⟨prime_2, prime_3, prime_7, prime_67, trivial⟩ (by decide +kernel)

theorem prime_8734024427 : Nat.Prime 8734024427 :=
  PrimorialRange.Pocklington.pock_of 8734024427 1 2 34 [(2, 1), (41, 1), (5407, 1), (19699, 1)] ⟨prime_2, prime_41, prime_5407, prime_19699, trivial⟩ (by decide +kernel)

theorem prime_157212439687 : Nat.Prime 157212439687 :=
  PrimorialRange.Pocklington.pock_of 157212439687 1 3 38 [(2, 1), (3, 2), (8734024427, 1)] ⟨prime_2, prime_3, prime_8734024427, trivial⟩ (by decide +kernel)

theorem prime_1986536387884933 : Nat.Prime 1986536387884933 :=
  PrimorialRange.Pocklington.pock_of 1986536387884933 1 2 51 [(2, 2), (3, 5), (13, 1), (157212439687, 1)] ⟨prime_2, prime_3, prime_13, prime_157212439687, trivial⟩ (by decide +kernel)

theorem prime_337 : Nat.Prime 337 := by norm_num

theorem prime_1039 : Nat.Prime 1039 :=
  PrimorialRange.Pocklington.pock_of 1039 1 3 11 [(2, 1), (3, 1), (173, 1)] ⟨prime_2, prime_3, prime_173, trivial⟩ (by decide +kernel)

theorem prime_157 : Nat.Prime 157 := by norm_num

theorem prime_43961 : Nat.Prime 43961 :=
  PrimorialRange.Pocklington.pock_of 43961 1 6 16 [(2, 3), (5, 1), (7, 1), (157, 1)] ⟨prime_2, prime_5, prime_7, prime_157, trivial⟩ (by decide +kernel)

theorem prime_479 : Nat.Prime 479 := by norm_num

theorem prime_75683 : Nat.Prime 75683 :=
  PrimorialRange.Pocklington.pock_of 75683 1 2 17 [(2, 1), (79, 1), (479, 1)] ⟨prime_2, prime_79, prime_479, trivial⟩ (by decide +kernel)

theorem prime_244641789504400891 : Nat.Prime 244641789504400891 :=
  PrimorialRange.Pocklington.pock_of 244641789504400891 1 2 58 [(2, 1), (3, 1), (5, 1), (7, 1), (337, 1), (1039, 1), (43961, 1), (75683, 1)] ⟨prime_2, prime_3, prime_5, prime_7, prime_337, prime_1039, prime_43961, prime_75683, trivial⟩ (by decide +kernel)

theorem prime_151 : Nat.Prime 151 := by norm_num

theorem prime_757 : Nat.Prime 757 := by norm_num

theorem prime_72673 : Nat.Prime 72673 :=
  PrimorialRange.Pocklington.pock_of 72673 1 5 17 [(2, 5), (3, 1), (757, 1)] ⟨prime_2, prime_3, prime_757, trivial⟩ (by decide +kernel)

theorem prime_37 : Nat.Prime 37 := by norm_num

theorem prime_73009 : Nat.Prime 73009 :=
  PrimorialRange.Pocklington.pock_of 73009 1 7 17 [(2, 4), (3, 3), (13, 2)] ⟨prime_2, prime_3, prime_13, trivial⟩ (by decide +kernel)

theorem prime_2190271 : Nat.Prime 2190271 :=
  PrimorialRange.Pocklington.pock_of 2190271 1 3 22 [(2, 1), (3, 1), (5, 1), (73009, 1)] ⟨prime_2, prime_3, prime_5, prime_73009, trivial⟩ (by decide +kernel)

theorem prime_11021443673 : Nat.Prime 11021443673 :=
  PrimorialRange.Pocklington.pock_of 11021443673 1 3 34 [(2, 3), (17, 1), (37, 1), (2190271, 1)] ⟨prime_2, prime_17, prime_37, prime_2190271, trivial⟩ (by decide +kernel)

theorem prime_4124714002079524163017 : Nat.Prime 4124714002079524163017 :=
  PrimorialRange.Pocklington.pock_of 4124714002079524163017 1 10 72 [(2, 3), (3, 1), (7, 2), (29, 1), (151, 1), (72673, 1), (11021443673, 1)] ⟨prime_2, prime_3, prime_7, prime_29, prime_151, prime_72673, prime_11021443673, trivial⟩ (by decide +kernel)

theorem prime_313 : Nat.Prime 313 := by norm_num

theorem prime_1879 : Nat.Prime 1879 :=
  PrimorialRange.Pocklington.pock_of 1879 1 6 11 [(2, 1), (3, 1), (313, 1)] ⟨prime_2, prime_3, prime_313, trivial⟩ (by decide +kernel)

theorem prime_7517 : Nat.Prime 7517 :=
  PrimorialRange.Pocklington.pock_of 7517 1 2 13 [(2, 2), (1879, 1)] ⟨prime_2, prime_1879, trivial⟩ (by decide +kernel)

theorem prime_42461 : Nat.Prime 42461 :=
  PrimorialRange.Pocklington.pock_of 42461 1 2 16 [(2, 2), (5, 1), (11, 1), (193, 1)] ⟨prime_2, prime_5, prime_11, prime_193, trivial⟩ (by decide +kernel)

theorem prime_16814557 : Nat.Prime 16814557 :=
  PrimorialRange.Pocklington.pock_of 16814557 1 2 25 [(2, 2), (3, 2), (11, 1), (42461, 1)] ⟨prime_2, prime_3, prime_11, prime_42461, trivial⟩ (by decide +kernel)

theorem prime_10617182097397 : Nat.Prime 10617182097397 :=
  PrimorialRange.Pocklington.pock_of 10617182097397 1 2 44 [(2, 2), (3, 1), (7, 1), (7517, 1), (16814557, 1)] ⟨prime_2, prime_3, prime_7, prime_7517, prime_16814557, trivial⟩ (by decide +kernel)

theorem prime_16033 : Nat.Prime 16033 :=
  PrimorialRange.Pocklington.pock_of 16033 1 5 14 [(2, 5), (3, 1), (167, 1)] ⟨prime_2, prime_3, prime_167, trivial⟩ (by decide +kernel)

theorem prime_96199 : Nat.Prime 96199 :=
  PrimorialRange.Pocklington.pock_of 96199 1 3 17 [(2, 1), (3, 1), (16033, 1)] ⟨prime_2, prime_3, prime_16033, trivial⟩ (by decide +kernel)

theorem prime_29244497 : Nat.Prime 29244497 :=
  PrimorialRange.Pocklington.pock_of 29244497 1 3 25 [(2, 4), (19, 1), (96199, 1)] ⟨prime_2, prime_19, prime_96199, trivial⟩ (by decide +kernel)

theorem prime_97033241047 : Nat.Prime 97033241047 :=
  PrimorialRange.Pocklington.pock_of 97033241047 1 3 37 [(2, 1), (3, 1), (7, 1), (79, 1), (29244497, 1)] ⟨prime_2, prime_3, prime_7, prime_79, prime_29244497, trivial⟩ (by decide +kernel)

theorem prime_2113 : Nat.Prime 2113 :=
  PrimorialRange.Pocklington.pock_of 2113 1 5 12 [(2, 6), (3, 1), (11, 1)] ⟨prime_2, prime_3, prime_11, trivial⟩ (by decide +kernel)

theorem prime_373 : Nat.Prime 373 := by norm_num

theorem prime_75347 : Nat.Prime 75347 :=
  PrimorialRange.Pocklington.pock_of 75347 1 2 17 [(2, 1), (101, 1), (373, 1)] ⟨prime_2, prime_101, prime_373, trivial⟩ (by decide +kernel)

theorem prime_99643961434993 : Nat.Prime 99643961434993 :=
  PrimorialRange.Pocklington.pock_of 99643961434993 1 5 47 [(2, 4), (3, 1), (13, 1), (17, 1), (59, 1), (2113, 1), (75347, 1)] ⟨prime_2, prime_3, prime_13, prime_17, prime_59, prime_2113, prime_75347, trivial⟩ (by decide +kernel)

theorem prime_113 : Nat.Prime 113 := by norm_num

theorem prime_14073247 : Nat.Prime 14073247 :=
  PrimorialRange.Pocklington.pock_of 14073247 1 3 24 [(2, 1), (3, 2), (11, 1), (17, 1), (37, 1), (113, 1)] ⟨prime_2, prime_3, prime_11, prime_17, prime_37, prime_113, trivial⟩ (by decide +kernel)

theorem prime_1069 : Nat.Prime 1069 :=
  PrimorialRange.Pocklington.pock_of 1069 1 6 11 [(2, 2), (3, 1), (89, 1)] ⟨prime_2, prime_3, prime_89, trivial⟩ (by decide +kernel)

theorem prime_14303221 : Nat.Prime 14303221 :=
  PrimorialRange.Pocklington.pock_of 14303221 1 2 24 [(2, 2), (3, 1), (5, 1), (223, 1), (1069, 1)] ⟨prime_2, prime_3, prime_5, prime_223, prime_1069, trivial⟩ (by decide +kernel)

theorem prime_2317121803 : Nat.Prime 2317121803 :=
  PrimorialRange.Pocklington.pock_of 2317121803 1 3 32 [(2, 1), (3, 4), (14303221, 1)] ⟨prime_2, prime_3, prime_14303221, trivial⟩ (by decide +kernel)

theorem prime_17609090829860344141 : Nat.Prime 17609090829860344141 :=
  PrimorialRange.Pocklington.pock_of 17609090829860344141 1 13 64 [(2, 2), (3, 3), (5, 1), (14073247, 1), (2317121803, 1)] ⟨prime_2, prime_3, prime_5, prime_14073247, prime_2317121803, trivial⟩ (by decide +kernel)

theorem prime_347 : Nat.Prime 347 := by norm_num

theorem prime_97 : Nat.Prime 97 := by norm_num

theorem prime_5821 : Nat.Prime 5821 :=
  PrimorialRange.Pocklington.pock_of 5821 1 6 13 [(2, 2), (3, 1), (5, 1), (97, 1)] ⟨prime_2, prime_3, prime_5, prime_97, trivial⟩ (by decide +kernel)

theorem prime_19977673 : Nat.Prime 19977673 :=
  PrimorialRange.Pocklington.pock_of 19977673 1 5 25 [(2, 3), (3, 1), (11, 1), (13, 1), (5821, 1)] ⟨prime_2, prime_3, prime_11, prime_13, prime_5821, trivial⟩ (by decide +kernel)

theorem prime_263425596179 : Nat.Prime 263425596179 :=
  PrimorialRange.Pocklington.pock_of 263425596179 1 2 38 [(2, 1), (19, 1), (347, 1), (19977673, 1)] ⟨prime_2, prime_19, prime_347, prime_19977673, trivial⟩ (by decide +kernel)

theorem prime_132766500474217 : Nat.Prime 132766500474217 :=
  PrimorialRange.Pocklington.pock_of 132766500474217 1 5 47 [(2, 3), (3, 2), (7, 1), (263425596179, 1)] ⟨prime_2, prime_3, prime_7, prime_263425596179, trivial⟩ (by decide +kernel)

theorem prime_53903199192532103 : Nat.Prime 53903199192532103 :=
  PrimorialRange.Pocklington.pock_of 53903199192532103 1 5 56 [(2, 1), (7, 1), (29, 1), (132766500474217, 1)] ⟨prime_2, prime_7, prime_29, prime_132766500474217, trivial⟩ (by decide +kernel)

theorem prime_263263224856326791053 : Nat.Prime 263263224856326791053 :=
  PrimorialRange.Pocklington.pock_of 263263224856326791053 1 7 68 [(2, 2), (3, 1), (11, 1), (37, 1), (53903199192532103, 1)] ⟨prime_2, prime_3, prime_11, prime_37, prime_53903199192532103, trivial⟩ (by decide +kernel)

theorem prime_9697 : Nat.Prime 9697 :=
  PrimorialRange.Pocklington.pock_of 9697 1 10 14 [(2, 5), (3, 1), (101, 1)] ⟨prime_2, prime_3, prime_101, trivial⟩ (by decide +kernel)

theorem prime_71 : Nat.Prime 71 := by norm_num

theorem prime_12781 : Nat.Prime 12781 :=
  PrimorialRange.Pocklington.pock_of 12781 1 2 14 [(2, 2), (3, 2), (5, 1), (71, 1)] ⟨prime_2, prime_3, prime_5, prime_71, trivial⟩ (by decide +kernel)

theorem prime_1259 : Nat.Prime 1259 :=
  PrimorialRange.Pocklington.pock_of 1259 1 2 11 [(2, 1), (17, 1), (37, 1)] ⟨prime_2, prime_17, prime_37, trivial⟩ (by decide +kernel)

theorem prime_13997563 : Nat.Prime 13997563 :=
  PrimorialRange.Pocklington.pock_of 13997563 1 19 24 [(2, 1), (3, 1), (17, 1), (109, 1), (1259, 1)] ⟨prime_2, prime_3, prime_17, prime_109, prime_1259, trivial⟩ (by decide +kernel)

theorem prime_437174882590569733 : Nat.Prime 437174882590569733 :=
  PrimorialRange.Pocklington.pock_of 437174882590569733 1 2 59 [(2, 2), (3, 2), (7, 1), (9697, 1), (12781, 1), (13997563, 1)] ⟨prime_2, prime_3, prime_7, prime_9697, prime_12781, prime_13997563, trivial⟩ (by decide +kernel)

theorem prime_5237 : Nat.Prime 5237 :=
  PrimorialRange.Pocklington.pock_of 5237 1 3 13 [(2, 2), (7, 1), (11, 1), (17, 1)] ⟨prime_2, prime_7, prime_11, prime_17, trivial⟩ (by decide +kernel)

theorem prime_7673 : Nat.Prime 7673 :=
  PrimorialRange.Pocklington.pock_of 7673 1 3 13 [(2, 3), (7, 1), (137, 1)] ⟨prime_2, prime_7, prime_137, trivial⟩ (by decide +kernel)

theorem prime_401835011 : Nat.Prime 401835011 :=
  PrimorialRange.Pocklington.pock_of 401835011 1 2 29 [(2, 1), (5, 1), (5237, 1), (7673, 1)] ⟨prime_2, prime_5, prime_5237, prime_7673, trivial⟩ (by decide +kernel)

theorem prime_12055050331 : Nat.Prime 12055050331 :=
  PrimorialRange.Pocklington.pock_of 12055050331 1 2 34 [(2, 1), (3, 1), (5, 1), (401835011, 1)] ⟨prime_2, prime_3, prime_5, prime_401835011, trivial⟩ (by decide +kernel)

theorem prime_144660603973 : Nat.Prime 144660603973 :=
  PrimorialRange.Pocklington.pock_of 144660603973 1 2 38 [(2, 2), (3, 1), (12055050331, 1)] ⟨prime_2, prime_3, prime_12055050331, trivial⟩ (by decide +kernel)

theorem prime_21401 : Nat.Prime 21401 :=
  PrimorialRange.Pocklington.pock_of 21401 1 3 15 [(2, 3), (5, 2), (107, 1)] ⟨prime_2, prime_5, prime_107, trivial⟩ (by decide +kernel)

theorem prime_1877 : Nat.Prime 1877 :=
  PrimorialRange.Pocklington.pock_of 1877 1 2 11 [(2, 2), (7, 1), (67, 1)] ⟨prime_2, prime_7, prime_67, trivial⟩ (by decide +kernel)

theorem prime_574363 : Nat.Prime 574363 :=
  PrimorialRange.Pocklington.pock_of 574363 1 3 20 [(2, 1), (3, 2), (17, 1), (1877, 1)] ⟨prime_2, prime_3, prime_17, prime_1877, trivial⟩ (by decide +kernel)

theorem prime_30311930360359 : Nat.Prime 30311930360359 :=
  PrimorialRange.Pocklington.pock_of 30311930360359 1 3 45 [(2, 1), (3, 2), (137, 1), (21401, 1), (574363, 1)] ⟨prime_2, prime_3, prime_137, prime_21401, prime_574363, trivial⟩ (by decide +kernel)

theorem prime_241 : Nat.Prime 241 := by norm_num

theorem prime_38561 : Nat.Prime 38561 :=
  PrimorialRange.Pocklington.pock_of 38561 1 3 16 [(2, 5), (5, 1), (241, 1)] ⟨prime_2, prime_5, prime_241, trivial⟩ (by decide +kernel)

theorem prime_231367 : Nat.Prime 231367 :=
  PrimorialRange.Pocklington.pock_of 231367 1 3 18 [(2, 1), (3, 1), (38561, 1)] ⟨prime_2, prime_3, prime_38561, trivial⟩ (by decide +kernel)

theorem prime_23 : Nat.Prime 23 := by norm_num

theorem prime_25541 : Nat.Prime 25541 :=
  PrimorialRange.Pocklington.pock_of 25541 1 2 15 [(2, 2), (5, 1), (1277, 1)] ⟨prime_2, prime_5, prime_1277, trivial⟩ (by decide +kernel)

theorem prime_2349773 : Nat.Prime 2349773 :=
  PrimorialRange.Pocklington.pock_of 2349773 1 2 22 [(2, 2), (23, 1), (25541, 1)] ⟨prime_2, prime_23, prime_25541, trivial⟩ (by decide +kernel)

theorem prime_1030779226694137 : Nat.Prime 1030779226694137 :=
  PrimorialRange.Pocklington.pock_of 1030779226694137 1 11 50 [(2, 3), (3, 1), (79, 1), (231367, 1), (2349773, 1)] ⟨prime_2, prime_3, prime_79, prime_231367, prime_2349773, trivial⟩ (by decide +kernel)

theorem prime_24611 : Nat.Prime 24611 :=
  PrimorialRange.Pocklington.pock_of 24611 1 13 15 [(2, 1), (5, 1), (23, 1), (107, 1)] ⟨prime_2, prime_5, prime_23, prime_107, trivial⟩ (by decide +kernel)

theorem prime_49223 : Nat.Prime 49223 :=
  PrimorialRange.Pocklington.pock_of 49223 1 5 16 [(2, 1), (24611, 1)] ⟨prime_2, prime_24611, trivial⟩ (by decide +kernel)

theorem prime_269 : Nat.Prime 269 := by norm_num

theorem prime_353 : Nat.Prime 353 := by norm_num

theorem prime_12344411 : Nat.Prime 12344411 :=
  PrimorialRange.Pocklington.pock_of 12344411 1 2 24 [(2, 1), (5, 1), (13, 1), (269, 1), (353, 1)] ⟨prime_2, prime_5, prime_13, prime_269, prime_353, trivial⟩ (by decide +kernel)

theorem prime_24688823 : Nat.Prime 24688823 :=
  PrimorialRange.Pocklington.pock_of 24688823 1 5 25 [(2, 1), (12344411, 1)] ⟨prime_2, prime_12344411, trivial⟩ (by decide +kernel)

theorem prime_36457738035871 : Nat.Prime 36457738035871 :=
  PrimorialRange.Pocklington.pock_of 36457738035871 1 6 46 [(2, 1), (3, 1), (5, 1), (49223, 1), (24688823, 1)] ⟨prime_2, prime_3, prime_5, prime_49223, prime_24688823, trivial⟩ (by decide +kernel)

theorem prime_61 : Nat.Prime 61 := by norm_num

theorem prime_491 : Nat.Prime 491 := by norm_num

theorem prime_4421947 : Nat.Prime 4421947 :=
  PrimorialRange.Pocklington.pock_of 4421947 1 2 23 [(2, 1), (3, 1), (19, 1), (79, 1), (491, 1)] ⟨prime_2, prime_3, prime_19, prime_79, prime_491, trivial⟩ (by decide +kernel)

theorem prime_401371285297 : Nat.Prime 401371285297 :=
  PrimorialRange.Pocklington.pock_of 401371285297 1 5 39 [(2, 4), (3, 1), (31, 1), (61, 1), (4421947, 1)] ⟨prime_2, prime_3, prime_31, prime_61, prime_4421947, trivial⟩ (by decide +kernel)

end PrimorialRange.Certificate
