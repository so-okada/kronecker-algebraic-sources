import KroneckerArbitraryCoverConnectedClasses

/-! The actual finite-support representation weights in Lemma 7.78 (`lem:cover-stability`, p. 160), Claims 1(a) and 1(b). -/
noncomputable section
set_option autoImplicit false
namespace KroneckerArbitraryCoverStabilityWeight
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerManuscriptQuiverDefinitions.Representation
open KroneckerManuscriptCoverClasses KroneckerManuscriptCoverStableCoordinates
open KroneckerManuscriptBipartiteStability

variable {Q : Quiver}

def dimensionVector (R : Representation Q) (hR : R.support.Finite) : DimVecFin Q :=
  ⟨R.dimension, by
    have h : VecSupp R.dimension = R.support := by
      ext v; simp [VecSupp, mem_support_iff_dimension_pos]
    rw [h]; exact hR⟩

theorem theta_representation (p : Q.Covering K3) (a b : ℕ)
    (R : Representation Q) (hR : R.support.Finite) :
    theta p a b (dimensionVector R hR) =
      (a : ℤ) * R.finiteSnkDim (bipartition p) hR -
      (b : ℤ) * R.finiteSrcDim (bipartition p) hR := by
  have h := representation_parts (bipartition p) (dimensionVector R hR) R hR rfl
  change (a : ℤ) * VecSnkDim (bipartition p) _ - (b : ℤ) * VecSrcDim (bipartition p) _ = _
  rw [←h.1, ←h.2]

theorem stable_iff_theta (p : Q.Covering K3) (a b : ℕ) (ha : 0<a)
    (d : DimVecFin Q) (hd : d ∈ CovDim p a b)
    (R : Representation Q) (hR : R.support.Finite) (hDim : R.dimension=d.val) :
    Stable (bipartition p) R hR ↔
      ∀ W : R.SubRep,
        let S := SubRep.toRepresentation W
        let hS := subrepFiniteSupport hR W
        0 < S.finiteSrcDim (bipartition p) hS + S.finiteSnkDim (bipartition p) hS →
        S.finiteSrcDim (bipartition p) hS + S.finiteSnkDim (bipartition p) hS < a+b →
        0 < theta p a b (dimensionVector S hS) := by
  have h := representation_parts (bipartition p) d R hR hDim
  have hs := h.1.trans hd.1
  have ht := h.2.trans hd.2
  simp only [Stable, hs, ht, weight, positiveWeight, theta_representation]
  exact and_iff_right (by omega)

end KroneckerArbitraryCoverStabilityWeight
