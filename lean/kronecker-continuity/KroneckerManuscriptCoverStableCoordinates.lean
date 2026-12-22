import KroneckerManuscriptFiniteCoordinateStability

/-! Stable manuscript representations and finite-support coordinate representations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerManuscriptCoverStableCoordinates
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.Representation
open KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerManuscriptBipartiteStability KroneckerManuscriptCoverClasses
open KroneckerManuscriptFiniteCoordinateStability KroneckerFiniteSupportStability
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : Quiver}

def vector (d : DimVecFin Q) : Q.Vert →₀ ℕ :=
  Finsupp.ofSupportFinite d.val (by
    have h : Function.support d.val = VecSupp d.val := by ext v; simp [VecSupp]
    rw [h]
    exact d.property)

@[simp] theorem vector_apply (d : DimVecFin Q) (v : Q.Vert) : vector d v=d.val v := rfl

theorem representation_parts (B : Q.Bipartition) (d : DimVecFin Q)
    (R : Representation Q) (hR : R.support.Finite) (hd : R.dimension=d.val) :
    R.finiteSrcDim B hR=VecSrcDim B d ∧ R.finiteSnkDim B hR=VecSnkDim B d := by
  have he : R.support=VecSupp d.val := by
    ext v
    simp only [mem_support_iff_dimension_pos,hd,VecSupp,Set.mem_ofPred_eq]
  constructor <;> simp only [finiteSrcDim,finiteSnkDim,partDim,VecSrcDim,VecSnkDim,hd,he]

theorem hasStable_iff (p : Q.Covering K3) (a b : ℕ) (ha : 0<a)
    (d : DimVecFin Q) (hd : d ∈ CovDim p a b) :
    HasStableRepresentation p d ↔
      ∃ S : KroneckerFiniteQuiverHom.Representation Q.source Q.target (fun v => vector d v),
        FiniteSupportStable (vector d) (negativeVertexWeight (bipartition p) a b) S := by
  constructor
  · rintro ⟨R,hD,hR,hstable⟩
    let e : ∀ v, R.Space v ≃ₗ[ℂ] KroneckerFiniteQuiverHom.Space (vector d v) := fun v => by
      rw [vector_apply,←hD]
      exact R.coordinates v
    have hd' : ∀ v, R.dimension v=vector d v := congrFun hD
    have ht := (stable_iff_coordinates (bipartition p) R hR (vector d) hd' e).mp hstable
    have hparts := representation_parts (bipartition p) d R hR hD
    have hs : R.finiteSrcDim (bipartition p) hR=a := hparts.1.trans hd.1
    have hb : R.finiteSnkDim (bipartition p) hR=b := hparts.2.trans hd.2
    rw [hs,hb] at ht
    exact ⟨_,ht.2⟩
  · rintro ⟨S,hS⟩
    let R := Representation.ofCoordinates (fun v => vector d v) S
    have hD : R.dimension=d.val := by funext v; exact ofCoordinates_dimension _ S v
    have he : R.support=VecSupp d.val := by
      ext v
      simp only [mem_support_iff_dimension_pos,hD,VecSupp,Set.mem_ofPred_eq]
    have hR : R.support.Finite := he.symm ▸ d.property
    have hd' : ∀ v, R.dimension v=vector d v := congrFun hD
    let e : ∀ v, R.Space v ≃ₗ[ℂ] KroneckerFiniteQuiverHom.Space (vector d v) :=
      fun _ => LinearEquiv.refl ℂ _
    have hc : KroneckerFiniteQuiverHom.inCoordinates e R.toRepresentationOn=S := by
      apply KroneckerFiniteSupportInducedQuiver.representation_ext
      funext a
      simp [KroneckerFiniteQuiverHom.inCoordinates,e,R,Representation.ofCoordinates,toRepresentationOn]
    have hparts := representation_parts (bipartition p) d R hR hD
    have hs : R.finiteSrcDim (bipartition p) hR=a := hparts.1.trans hd.1
    have hb : R.finiteSnkDim (bipartition p) hR=b := hparts.2.trans hd.2
    refine ⟨R,hD,hR,(stable_iff_coordinates (bipartition p) R hR (vector d) hd' e).mpr ?_⟩
    rw [←total_eq (bipartition p) R hR (vector d) hd',hs,hb,hc]
    exact ⟨by omega,hS⟩

end KroneckerManuscriptCoverStableCoordinates
