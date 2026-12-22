import KroneckerManuscriptRevision

/-!
# Dimensions for a finite vertex set

SrcDim and SnkDim sum the vertex dimensions over a specified bipartition. For an infinite
quiver with finite representation support, use KroneckerManuscriptFiniteSupportDimensions.

PDF references:
- Definition 7.26 (`def:bipartite-representation-dimensions`, p. 108)
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace KroneckerManuscriptQuiverDefinitions.Representation

/-- Definition 7.26. Total source dimension for the specified fixed bipartition. -/
def SrcDim {Q : Quiver} [Fintype Q.Vert] (B : Q.Bipartition)
    (R : Representation Q) : ℕ := by
  classical
  exact ∑ v : Q.Vert, if v ∈ B.sources then R.dimension v else 0

/-- Definition 7.26. Total sink dimension for the specified fixed bipartition. -/
def SnkDim {Q : Quiver} [Fintype Q.Vert] (B : Q.Bipartition)
    (R : Representation Q) : ℕ := by
  classical
  exact ∑ v : Q.Vert, if v ∈ B.sinks then R.dimension v else 0

/-- Definition 7.26(2). The pair of total source and sink dimensions on a finite vertex set. -/
def totalDimensionPair {Q : Quiver} [Fintype Q.Vert] (B : Q.Bipartition)
    (R : Representation Q) : ℕ × ℕ := (R.SrcDim B, R.SnkDim B)

end KroneckerManuscriptQuiverDefinitions.Representation
