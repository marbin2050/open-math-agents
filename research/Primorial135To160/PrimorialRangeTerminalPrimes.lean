import PrimorialRangeVerifier

/-! Shared terminal Pocklington certificates needed by indices136 through140 only. -/
set_option maxRecDepth 16384
set_option maxHeartbeats 0
namespace PrimorialRange.Certificate

theorem prime_2 : Nat.Prime 2 := by norm_num

theorem prime_3 : Nat.Prime 3 := by norm_num

theorem prime_29 : Nat.Prime 29 := by norm_num

theorem prime_31 : Nat.Prime 31 := by norm_num

theorem prime_163 : Nat.Prime 163 := by norm_num

theorem prime_167 : Nat.Prime 167 := by norm_num

theorem prime_79 : Nat.Prime 79 := by norm_num

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem prime_67 : Nat.Prime 67 := by norm_num

theorem prime_8443 : Nat.Prime 8443 :=
  PrimorialRange.Pocklington.pock_of 8443 1 2 14 [(2, 1), (3, 2), (7, 1), (67, 1)] ⟨prime_2, prime_3, prime_7, prime_67, trivial⟩ (by decide +kernel)

theorem prime_10671953 : Nat.Prime 10671953 :=
  PrimorialRange.Pocklington.pock_of 10671953 1 5 24 [(2, 4), (79, 1), (8443, 1)] ⟨prime_2, prime_79, prime_8443, trivial⟩ (by decide +kernel)

theorem prime_25071418379432353 : Nat.Prime 25071418379432353 :=
  PrimorialRange.Pocklington.pock_of 25071418379432353 1 5 55 [(2, 5), (3, 1), (29, 1), (31, 1), (163, 1), (167, 1), (10671953, 1)] ⟨prime_2, prime_3, prime_29, prime_31, prime_163, prime_167, prime_10671953, trivial⟩ (by decide +kernel)

theorem prime_11 : Nat.Prime 11 := by norm_num

theorem prime_193 : Nat.Prime 193 := by norm_num

theorem prime_12739 : Nat.Prime 12739 :=
  PrimorialRange.Pocklington.pock_of 12739 1 2 14 [(2, 1), (3, 1), (11, 1), (193, 1)] ⟨prime_2, prime_3, prime_11, prime_193, trivial⟩ (by decide +kernel)

theorem prime_173 : Nat.Prime 173 := by norm_num

theorem prime_4153 : Nat.Prime 4153 :=
  PrimorialRange.Pocklington.pock_of 4153 1 5 13 [(2, 3), (3, 1), (173, 1)] ⟨prime_2, prime_3, prime_173, trivial⟩ (by decide +kernel)

theorem prime_66449 : Nat.Prime 66449 :=
  PrimorialRange.Pocklington.pock_of 66449 1 3 17 [(2, 4), (4153, 1)] ⟨prime_2, prime_4153, trivial⟩ (by decide +kernel)

theorem prime_19 : Nat.Prime 19 := by norm_num

theorem prime_271 : Nat.Prime 271 := by norm_num

theorem prime_739 : Nat.Prime 739 := by norm_num

theorem prime_17 : Nat.Prime 17 := by norm_num

theorem prime_1123 : Nat.Prime 1123 :=
  PrimorialRange.Pocklington.pock_of 1123 1 2 11 [(2, 1), (3, 1), (11, 1), (17, 1)] ⟨prime_2, prime_3, prime_11, prime_17, trivial⟩ (by decide +kernel)

theorem prime_127 : Nat.Prime 127 := by norm_num

theorem prime_11177 : Nat.Prime 11177 :=
  PrimorialRange.Pocklington.pock_of 11177 1 3 14 [(2, 3), (11, 1), (127, 1)] ⟨prime_2, prime_11, prime_127, trivial⟩ (by decide +kernel)

theorem prime_199 : Nat.Prime 199 := by norm_num

theorem prime_21493 : Nat.Prime 21493 :=
  PrimorialRange.Pocklington.pock_of 21493 1 2 15 [(2, 2), (3, 3), (199, 1)] ⟨prime_2, prime_3, prime_199, trivial⟩ (by decide +kernel)

theorem prime_2053049269421360867 : Nat.Prime 2053049269421360867 :=
  PrimorialRange.Pocklington.pock_of 2053049269421360867 1 2 61 [(2, 1), (19, 1), (271, 1), (739, 1), (1123, 1), (11177, 1), (21493, 1)] ⟨prime_2, prime_19, prime_271, prime_739, prime_1123, prime_11177, prime_21493, trivial⟩ (by decide +kernel)

theorem prime_41709444005838084602714259289 : Nat.Prime 41709444005838084602714259289 :=
  PrimorialRange.Pocklington.pock_of 41709444005838084602714259289 1 11 96 [(2, 3), (3, 1), (12739, 1), (66449, 1), (2053049269421360867, 1)] ⟨prime_2, prime_3, prime_12739, prime_66449, prime_2053049269421360867, trivial⟩ (by decide +kernel)

theorem prime_223 : Nat.Prime 223 := by norm_num

theorem prime_228353 : Nat.Prime 228353 :=
  PrimorialRange.Pocklington.pock_of 228353 1 3 18 [(2, 10), (223, 1)] ⟨prime_2, prime_223, trivial⟩ (by decide +kernel)

theorem prime_53 : Nat.Prime 53 := by norm_num

theorem prime_59 : Nat.Prime 59 := by norm_num

theorem prime_5783 : Nat.Prime 5783 :=
  PrimorialRange.Pocklington.pock_of 5783 1 7 13 [(2, 1), (7, 2), (59, 1)] ⟨prime_2, prime_7, prime_59, trivial⟩ (by decide +kernel)

theorem prime_80963 : Nat.Prime 80963 :=
  PrimorialRange.Pocklington.pock_of 80963 1 5 17 [(2, 1), (7, 1), (5783, 1)] ⟨prime_2, prime_7, prime_5783, trivial⟩ (by decide +kernel)

theorem prime_67120432039 : Nat.Prime 67120432039 :=
  PrimorialRange.Pocklington.pock_of 67120432039 1 6 36 [(2, 1), (3, 2), (11, 1), (53, 1), (79, 1), (80963, 1)] ⟨prime_2, prime_3, prime_11, prime_53, prime_79, prime_80963, trivial⟩ (by decide +kernel)

theorem prime_1747295329983801439 : Nat.Prime 1747295329983801439 :=
  PrimorialRange.Pocklington.pock_of 1747295329983801439 1 6 61 [(2, 1), (3, 1), (19, 1), (228353, 1), (67120432039, 1)] ⟨prime_2, prime_3, prime_19, prime_228353, prime_67120432039, trivial⟩ (by decide +kernel)

theorem prime_367 : Nat.Prime 367 := by norm_num

theorem prime_13 : Nat.Prime 13 := by norm_num

theorem prime_47 : Nat.Prime 47 := by norm_num

theorem prime_1223 : Nat.Prime 1223 :=
  PrimorialRange.Pocklington.pock_of 1223 1 5 11 [(2, 1), (13, 1), (47, 1)] ⟨prime_2, prime_13, prime_47, trivial⟩ (by decide +kernel)

theorem prime_2447 : Nat.Prime 2447 :=
  PrimorialRange.Pocklington.pock_of 2447 1 5 12 [(2, 1), (1223, 1)] ⟨prime_2, prime_1223, trivial⟩ (by decide +kernel)

theorem prime_19577 : Nat.Prime 19577 :=
  PrimorialRange.Pocklington.pock_of 19577 1 3 15 [(2, 3), (2447, 1)] ⟨prime_2, prime_2447, trivial⟩ (by decide +kernel)

theorem prime_469849 : Nat.Prime 469849 :=
  PrimorialRange.Pocklington.pock_of 469849 1 11 19 [(2, 3), (3, 1), (19577, 1)] ⟨prime_2, prime_3, prime_19577, trivial⟩ (by decide +kernel)

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem prime_109 : Nat.Prime 109 := by norm_num

theorem prime_76519 : Nat.Prime 76519 :=
  PrimorialRange.Pocklington.pock_of 76519 1 3 17 [(2, 1), (3, 3), (13, 1), (109, 1)] ⟨prime_2, prime_3, prime_13, prime_109, trivial⟩ (by decide +kernel)

theorem prime_14538611 : Nat.Prime 14538611 :=
  PrimorialRange.Pocklington.pock_of 14538611 1 6 24 [(2, 1), (5, 1), (19, 1), (76519, 1)] ⟨prime_2, prime_5, prime_19, prime_76519, trivial⟩ (by decide +kernel)

theorem prime_959548327 : Nat.Prime 959548327 :=
  PrimorialRange.Pocklington.pock_of 959548327 1 3 30 [(2, 1), (3, 1), (11, 1), (14538611, 1)] ⟨prime_2, prime_3, prime_11, prime_14538611, trivial⟩ (by decide +kernel)

theorem prime_992755893807555847 : Nat.Prime 992755893807555847 :=
  PrimorialRange.Pocklington.pock_of 992755893807555847 1 7 60 [(2, 1), (3, 1), (367, 1), (469849, 1), (959548327, 1)] ⟨prime_2, prime_3, prime_367, prime_469849, prime_959548327, trivial⟩ (by decide +kernel)

theorem prime_773 : Nat.Prime 773 := by norm_num

theorem prime_1787 : Nat.Prime 1787 :=
  PrimorialRange.Pocklington.pock_of 1787 1 2 11 [(2, 1), (19, 1), (47, 1)] ⟨prime_2, prime_19, prime_47, trivial⟩ (by decide +kernel)

theorem prime_389567 : Nat.Prime 389567 :=
  PrimorialRange.Pocklington.pock_of 389567 1 5 19 [(2, 1), (109, 1), (1787, 1)] ⟨prime_2, prime_109, prime_1787, trivial⟩ (by decide +kernel)

theorem prime_107 : Nat.Prime 107 := by norm_num

theorem prime_1189627 : Nat.Prime 1189627 :=
  PrimorialRange.Pocklington.pock_of 1189627 1 2 21 [(2, 1), (3, 1), (17, 1), (107, 1), (109, 1)] ⟨prime_2, prime_3, prime_17, prime_107, prime_109, trivial⟩ (by decide +kernel)

theorem prime_1935921787954173629 : Nat.Prime 1935921787954173629 :=
  PrimorialRange.Pocklington.pock_of 1935921787954173629 1 2 61 [(2, 2), (7, 1), (193, 1), (773, 1), (389567, 1), (1189627, 1)] ⟨prime_2, prime_7, prime_193, prime_773, prime_389567, prime_1189627, trivial⟩ (by decide +kernel)

end PrimorialRange.Certificate
