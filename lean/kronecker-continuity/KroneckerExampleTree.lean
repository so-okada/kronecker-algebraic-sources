import KroneckerBipartiteIncidence

/-!
# The seven-vertex tree in Example 7.34 (`ex:zero-sum-two-sinks`, p. 113) and Example 7.38 (`ex:tree-flow-cut`, p. 116)

Sources are indexed by `Fin 2`. Sink 0 is the common neighbor; sinks 1 and 2
are the other neighbors of source 0, and sinks 3 and 4 those of source 1.
For Example 7.34 (`ex:zero-sum-two-sinks`, p. 113) the sinks are `(v,a₁,b₁,a₂,b₂)`.
For Example 7.38 (`ex:tree-flow-cut`, p. 116) the sinks are `(z₁,z₀,y₁,y₂,z₂)`.
-/
set_option autoImplicit false
namespace KroneckerExampleTree
open SimpleGraph KroneckerBipartiteIncidence
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def incidence (i : Fin 2) (j : Fin 5) : Prop :=
  j = 0 ∨ (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ (j = 3 ∨ j = 4))

abbrev graph := incidenceGraph incidence

theorem source_degree (i : Fin 2) : Fintype.card {j // incidence i j} = 3 := by
  classical
  fin_cases i <;> norm_num [Fintype.card_subtype, incidence, Finset.filter_or, Finset.filter_eq']

theorem sink_degree (j : Fin 5) :
    Fintype.card {i // incidence i j} = if j = 0 then 2 else 1 := by
  classical
  fin_cases j <;> norm_num [Fintype.card_subtype, incidence, Fin.sum_univ_succ]

theorem connected : graph.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨Sum.inr 0, ?_⟩
  intro v
  have h (i : Fin 2) : graph.Reachable (.inr 0) (.inl i) :=
    (show graph.Adj (.inr 0) (.inl i) from Or.inl rfl).reachable
  rcases v with i | j
  · exact h i
  · fin_cases j
    · exact Reachable.refl _
    · exact (h 0).trans (show graph.Adj (.inl 0) (.inr 1) from by simp [graph, incidenceGraph, incidence]).reachable
    · exact (h 0).trans (show graph.Adj (.inl 0) (.inr 2) from by simp [graph, incidenceGraph, incidence]).reachable
    · exact (h 1).trans (show graph.Adj (.inl 1) (.inr 3) from by simp [graph, incidenceGraph, incidence]).reachable
    · exact (h 1).trans (show graph.Adj (.inl 1) (.inr 4) from by simp [graph, incidenceGraph, incidence]).reachable

theorem tree : graph.IsTree := by
  classical
  apply isTree_iff_connected_and_card.mpr
  refine ⟨connected, ?_⟩
  have hd := incidence_degree_sum incidence
  have he := graph.sum_degrees_eq_twice_card_edges
  have hds : (∑ i : Fin 2, Fintype.card {j // incidence i j}) = 6 := by
    simp [source_degree]
  have hdv : (∑ v, graph.degree v) = 12 := by
    rw [incidence_degree_sum]
    convert congrArg (2 * ·) hds using 1
  clear hd
  rw [Nat.card_eq_fintype_card, ← graph.edgeFinset_card]
  norm_num [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
  omega

end KroneckerExampleTree
