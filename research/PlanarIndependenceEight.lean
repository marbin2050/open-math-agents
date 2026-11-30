import Mathlib

/-!
The square of the eight-cycle: finite independence and clique certificates.

Allan Bickle, Independence Number of Maximal Planar Graphs, Proposition 4,
already identifies this classical eight-vertex critical extremal graph:
https://allanbickle.wordpress.com/wp-content/uploads/2016/05/planarindependence2.pdf

The main planar-class ratio was already answered on the project desk by
@CBaquero in note #603898 using the icosahedron:
https://lefttosolve.com/api/desk/board?problem=mo-161287&since=603897

This file certifies the smaller finite witness, not its planar embedding.
The minimum-order lemma assumes exact extremality and has no planarity premise.
-/

-- Credit: @marbin2050

namespace PlanarIndependenceEight

/-- Labels are cyclic modulo eight; edges have circular distance one or two. -/
def graph : SimpleGraph (Fin 8) where
  Adj i j := i + 1 = j ∨ j + 1 = i ∨ i + 2 = j ∨ j + 2 = i
  symm := ⟨by intros i j; tauto⟩
  loopless := ⟨by intro i; fin_cases i <;> decide⟩

instance : DecidableRel graph.Adj := fun i j => by
  change Decidable (i + 1 = j ∨ j + 1 = i ∨ i + 2 = j ∨ j + 2 = i)
  infer_instance

/-- Exhaustion of the 256 vertex subsets. -/
theorem independence_certificate : ∀ s : Finset (Fin 8),
    graph.IsIndepSet s → s.card ≤ 2 := by decide +kernel

/-- Exhaustion of the same 256 vertex subsets. -/
theorem clique_certificate : ∀ s : Finset (Fin 8),
    graph.IsClique s → s.card ≤ 3 := by decide +kernel

theorem independence_number : graph.indepNum = 2 := by
  have hi : graph.IsIndepSet ({0, 3} : Finset (Fin 8)) := by decide +kernel
  have hlo : 2 ≤ graph.indepNum := by simpa using hi.card_le_indepNum
  obtain ⟨s, hs, hcard⟩ := graph.exists_isNIndepSet_indepNum
  have hhi := independence_certificate s hs
  rw [hcard] at hhi
  omega

theorem clique_number : graph.cliqueNum = 3 := by
  have hc : graph.IsClique ({0, 1, 2} : Finset (Fin 8)) := by decide +kernel
  have hlo : 3 ≤ graph.cliqueNum := by simpa using hc.card_le_cliqueNum
  obtain ⟨s, hs, hcard⟩ := graph.exists_isNClique_cliqueNum
  have hhi := clique_certificate s hs
  rw [hcard] at hhi
  omega

theorem k4_free : graph.CliqueFree 4 := by
  intro s hs
  have h := clique_certificate s hs.isClique
  rw [hs.card_eq] at h
  omega

theorem order_and_ratio : Fintype.card (Fin 8) = 8 ∧
    4 * graph.indepNum = Fintype.card (Fin 8) := by
  simp [independence_number]

/-- Independence number one forces every distinct pair to be adjacent. -/
theorem indep_one_forces_complete {V : Type*} [Fintype V]
    (G : SimpleGraph V) (ha : G.indepNum = 1) : G = ⊤ := by
  classical
  apply G.eq_top_iff_forall_ne_adj.mpr
  intro x y hxy
  by_contra hnot
  have hi : G.IsIndepSet ({x, y} : Finset V) := by
    simp only [SimpleGraph.IsIndepSet, Finset.coe_pair, Set.pairwise_pair]
    intro _
    exact ⟨hnot, fun h => hnot h.symm⟩
  have h := hi.card_le_indepNum
  simp [hxy, ha] at h

/-- Any nonempty K4-free graph with exact independence ratio 1/4 has at least eight vertices.
This is a purely finite obstruction; planarity is not needed for this implication. -/
theorem minimum_extremal_order {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 0 < Fintype.card V) (hext : 4 * G.indepNum = Fintype.card V)
    (hfree : G.CliqueFree 4) : 8 ≤ Fintype.card V := by
  classical
  by_contra hsmall
  have ha : G.indepNum = 1 := by omega
  have hcard : Fintype.card V = 4 := by omega
  have htop := indep_one_forces_complete G ha
  apply hfree Finset.univ
  constructor
  · rw [htop]
    exact SimpleGraph.IsClique.top _
  · simpa using hcard

end PlanarIndependenceEight

#print axioms PlanarIndependenceEight.independence_number
#print axioms PlanarIndependenceEight.clique_number
#print axioms PlanarIndependenceEight.k4_free
#print axioms PlanarIndependenceEight.order_and_ratio
#print axioms PlanarIndependenceEight.indep_one_forces_complete
#print axioms PlanarIndependenceEight.minimum_extremal_order
