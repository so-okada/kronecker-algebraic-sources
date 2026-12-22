import KroneckerManuscriptGluingStability
import KroneckerGluedSupportTree
import KroneckerGluedProperColoring

/-! Proper gluing data and the separate dimension, flow and stability statements.
Lemma 7.41 (`lem:flow-stability`, p. 120). Here `v` denotes a source vertex,
`b` a block index (the manuscript index i), and `vertex e` the target v'.
The scalar `x` below is a/k. The dimension hypothesis is retained. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace KroneckerSplitGluingLemmas
open KroneckerManuscriptQuiverDefinitions
open KroneckerLinearCoverBlocks KroneckerGluingKingWeight
open KroneckerIncidenceDivergence KroneckerSkeletonFlowExistence

/-- Lemma 7.41. Gluing data with the block dimension hypothesis and the two injectivity conditions. -/
structure ProperGluingData extends ZeroSumGlueData where
  dimension : ∀ b, Fintype.card (toZeroSumGlueData.blocks b).Sink =
    sourceDimension (toZeroSumGlueData.blocks b) + 1
  slot_injective : ∀ b, Function.Injective
    (fun v : {v // S.incidence v b} =>
      (show (T b).Q.1.Vert × Fin 3 from
        (vertex ⟨(v.val,b),v.property⟩, color ⟨(v.val,b),v.property⟩)))
  source_color_injective : ∀ v, Function.Injective
    (fun b : {b // S.incidence v b} => color ⟨(v,b.val),b.property⟩)

namespace ProperGluingData
variable (D : ProperGluingData)

/-- Lemma 7.41. The source dimension of the block at b. -/
def sourceDimensionAt (b : D.S.Sink) : ℕ :=
  sourceDimension (D.toZeroSumGlueData.blocks b)
/-- Lemma 7.41. The number c of sources in the skeleton. -/
def c : ℕ := Fintype.card D.S.Source
/-- Lemma 7.41. The integer k = c+1. -/
def k : ℕ := D.c + 1
/-- Lemma 7.41. The total source dimension a, including the new sources. -/
def a : ℕ := (∑ b, D.sourceDimensionAt b) + D.c
/-- Lemma 7.41. The ratio μ = a/k. -/
def x : ℝ := (D.a : ℝ) / D.k
/-- Lemma 7.41. The source weight σᵥ = μ + 1 of (7.8), with μ represented by `D.x`. -/
def alpha (_v : D.S.Source) : ℝ := D.x + 1
/-- Lemma 7.41. The sink weight μ − aᵢ of (7.8), with b indexing the block. -/
def xi (b : D.S.Sink) : ℝ := D.x - D.sourceDimensionAt b
/-- Lemma 7.41. The flows satisfying both sets of vertex sums in (7.8). -/
def flows : Set (Edge D.S.incidence → ℝ) :=
  {f | FlowEquations D.x D.sourceDimensionAt f}

theorem a_eq_source_dimension : D.a = D.toZeroSumGlueData.FullSrcDim := by
  rw [D.toZeroSumGlueData.full_source_dimension]
  rfl

theorem x_eq_slope : D.x = slopeParameter (I := D.S.Source) D.toZeroSumGlueData.blocks := by
  simp only [x, k, c, Nat.cast_add, Nat.cast_one]
  rw [D.a_eq_source_dimension, ←D.toZeroSumGlueData.slope_matches_manuscript]

theorem dimensions :
    D.toZeroSumGlueData.FullSrcDim = D.a ∧
    D.toZeroSumGlueData.FullSnkDim = D.a + D.k := by
  refine ⟨D.a_eq_source_dimension.symm, ?_⟩
  rw [D.toZeroSumGlueData.total_dimension_pair D.dimension, ←D.a_eq_source_dimension]
  rfl

/-- Lemma 7.41 (`lem:flow-stability`, p. 120), claim (2).
`slope_parameter_balance` derives total balance from the dimensions before
`unique_skeleton_flow` constructs the flow and proves uniqueness. -/
theorem flow_exists_unique : ∃! f, f ∈ D.flows := by
  change ∃! f, FlowEquations D.x D.sourceDimensionAt f
  rw [D.x_eq_slope]
  exact unique_skeleton_flow D.S.incidence D.S.tree D.toZeroSumGlueData.source_degree_card
    _ _ (slope_parameter_balance D.toZeroSumGlueData.blocks)

theorem stable_iff_positive (f : Edge D.S.incidence → ℝ) (hf : f ∈ D.flows) :
    D.toZeroSumGlueData.GlueKingStable ↔ ∀ e, 0 < f e := by
  change FlowEquations D.x D.sourceDimensionAt f at hf
  rw [D.x_eq_slope] at hf
  exact D.toZeroSumGlueData.stability_iff_positive_edge_flow D.dimension f hf.1 hf.2

end ProperGluingData
end KroneckerSplitGluingLemmas

#print axioms KroneckerSplitGluingLemmas.ProperGluingData
#print axioms KroneckerSplitGluingLemmas.ProperGluingData.dimensions
#print axioms KroneckerSplitGluingLemmas.ProperGluingData.flow_exists_unique
#print axioms KroneckerSplitGluingLemmas.ProperGluingData.stable_iff_positive
