import KroneckerExampleTree
import KroneckerIntermediateLemmas

/-!
# The concrete positive flow and its cut

Example 7.38 (`ex:tree-flow-cut`, p. 116).
The sink indices `(0,1,2,3,4)` denote `(z₁,z₀,y₁,y₂,z₂)`.
The source indices `(0,1)` denote `(x₁,x₂)`.
-/
noncomputable section
set_option autoImplicit false
namespace KroneckerExampleTreeFlow
open SimpleGraph KroneckerExampleTree KroneckerBipartiteIncidence
open KroneckerIncidenceDivergence KroneckerFlowEdgeExtension
open KroneckerTreeCutComponents KroneckerIntermediateLemmas
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def alpha (_ : Fin 2) : ℝ := 10/3
def xi (_ : Fin 5) : ℝ := 4/3
def flow (e : Edge incidence) : ℝ := if e.val.2 = 0 then 2/3 else 4/3

theorem balance : (∑ i, alpha i) = (20/3 : ℝ) ∧ (∑ j, xi j) = (20/3 : ℝ) := by
  norm_num [alpha, xi, Fin.sum_univ_succ]

theorem flow_table (i : Fin 2) (j : Fin 5) :
    extendFlow flow i j =
      (![![2/3,4/3,4/3,0,0],![2/3,0,0,4/3,4/3]] : Fin 2 → Fin 5 → ℝ) i j := by
  fin_cases i <;> fin_cases j <;> norm_num [extendFlow, flow, incidence]

theorem flow_equations :
    (∀ i, ∑ j, extendFlow flow i j = alpha i) ∧
    (∀ j, ∑ i, extendFlow flow i j = xi j) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [flow_table, alpha, Fin.sum_univ_succ]
  · intro j
    fin_cases j <;> norm_num [flow_table, xi, Fin.sum_univ_succ]

theorem flow_positive (e : Edge incidence) : 0 < flow e := by
  unfold flow
  split_ifs <;> norm_num

theorem unique_flow :
    ∃! f : Edge incidence → ℝ,
      (∀ i, ∑ j, extendFlow f i j = alpha i) ∧
      (∀ j, ∑ i, extendFlow f i j = xi j) :=
  tree_flow_exists_unique incidence tree alpha xi (balance.1.trans balance.2.symm)

/-- Example 7.38. Uniqueness of the displayed flow with the prescribed vertex sums. -/
theorem flow_is_unique (f : Edge incidence → ℝ)
    (hf : (∀ i, ∑ j, extendFlow f i j = alpha i) ∧
      (∀ j, ∑ i, extendFlow f i j = xi j)) : f = flow := by
  obtain ⟨g, _, hg⟩ := unique_flow
  exact (hg f hf).trans (hg flow flow_equations).symm

private abbrev cutGraph := graph.deleteEdges {s(Sum.inl 0, Sum.inr 0)}

private theorem cut_source_one : cutSide graph (.inl 0) (.inr 0) (.inl 1) := by
  apply SimpleGraph.Adj.reachable
  norm_num [cutGraph, SimpleGraph.deleteEdges_adj, incidenceGraph, incidence, Sym2.eq_iff]

private theorem cut_source_zero : ¬cutSide graph (.inl 0) (.inr 0) (.inl 0) :=
  tree_cut_excludes_source tree (show graph.Adj (.inl 0) (.inr 0) from Or.inl rfl)

theorem cut_sources : cutConnectors incidence 0 0 = ({1} : Finset (Fin 2)) := by
  ext i
  fin_cases i <;> simp [cutConnectors, cut_source_zero, cut_source_one]

theorem cut_sinks : cutBlocks incidence 0 0 = ({0,3,4} : Finset (Fin 5)) := by
  have hc : ∀ j, incidence 1 j → j ∈ cutBlocks incidence 0 0 := by
    intro j hj
    exact cut_is_connector_closed tree (Or.inl rfl)
      (show (1 : Fin 2) ∈ cutConnectors incidence 0 0 by rw [cut_sources]; simp) hj
  have h₁ : (1 : Fin 5) ∉ cutBlocks incidence 0 0 := by
    intro h
    have hs : cutSide graph (.inl 0) (.inr 0) (.inr 1) := by simpa [cutBlocks] using h
    have he : cutGraph.Adj (.inr 1) (.inl 0) := by
      norm_num [cutGraph, SimpleGraph.deleteEdges_adj, incidenceGraph, incidence, Sym2.eq_iff]
    exact cut_source_zero (hs.trans he.reachable)
  have h₂ : (2 : Fin 5) ∉ cutBlocks incidence 0 0 := by
    intro h
    have hs : cutSide graph (.inl 0) (.inr 0) (.inr 2) := by simpa [cutBlocks] using h
    have he : cutGraph.Adj (.inr 2) (.inl 0) := by
      norm_num [cutGraph, SimpleGraph.deleteEdges_adj, incidenceGraph, incidence, Sym2.eq_iff]
    exact cut_source_zero (hs.trans he.reachable)
  have h₀ := cut_block_included incidence (0 : Fin 2) (0 : Fin 5)
  have h₃ := hc 3 (by simp [incidence])
  have h₄ := hc 4 (by simp [incidence])
  ext j
  fin_cases j <;> simp_all

theorem source_closed :
    Finset.univ.filter (incidence (1 : Fin 2)) = ({0,3,4} : Finset (Fin 5)) := by
  ext j
  fin_cases j <;> simp [incidence]

theorem cut_formula :
    flow ⟨(0,0), Or.inl rfl⟩ =
      (∑ j ∈ cutBlocks incidence 0 0, xi j) -
        ∑ i ∈ cutConnectors incidence 0 0, alpha i := by
  rw [cut_sinks, cut_sources]
  norm_num [flow, xi, alpha]

/-- Example 7.38. The cut difference equals 2/3 and is positive. -/
theorem cut_value_and_positive :
    (∑ j ∈ ({0,3,4} : Finset (Fin 5)), xi j) -
      (∑ i ∈ ({1} : Finset (Fin 2)), alpha i) = (2/3 : ℝ) ∧ (0 : ℝ) < 2/3 := by
  norm_num [xi, alpha]

/-- The four leaf demands, the two residual weights and the shared sink equation. -/
theorem flow_arithmetic :
    alpha 0 - xi 1 - xi 2 = (2/3 : ℝ) ∧ alpha 1 - xi 3 - xi 4 = (2/3 : ℝ) ∧
    (10/3 : ℝ) - 4/3 - 4/3 = 2/3 ∧ (2/3 : ℝ) + 2/3 = 4/3 ∧
    xi 0 + xi 3 + xi 4 - alpha 1 = 3*(4/3 : ℝ) - 10/3 ∧
    3*(4/3 : ℝ) - 10/3 = 2/3 := by
  norm_num [alpha,xi]

/-- Read the six weights in drawing order. Sink 0 denotes z₁, and 4 denotes z₂. -/
theorem flow_figure_labels :
    (∑ i : Fin 2, Fintype.card {j // incidence i j}) = 6 ∧
    [extendFlow flow 0 1,extendFlow flow 0 2,extendFlow flow 0 0,
     extendFlow flow 1 0,extendFlow flow 1 4,extendFlow flow 1 3] =
      [4/3,4/3,2/3,2/3,4/3,4/3] := by
  constructor
  · simp [source_degree]
  · simp only [flow_table]
    rfl

end KroneckerExampleTreeFlow
