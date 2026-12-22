import KroneckerManuscriptCoverClasses
import KroneckerFiniteSupportStability

/-! Coordinate stability for manuscript representations on an infinite quiver
with finite support. All subrepresentations are retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerManuscriptFiniteCoordinateStability
open KroneckerManuscriptQuiverDefinitions
open KroneckerManuscriptQuiverDefinitions.Representation
open KroneckerManuscriptBipartiteStability
open KroneckerFiniteSupportInducedQuiver KroneckerFiniteSupportStability
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : Quiver}

theorem partDim_on_finset (R : Representation Q) (hR : R.support.Finite)
    (S : Set Q.Vert) (T : Finset Q.Vert) (hT : R.support ⊆ (T : Set Q.Vert)) :
    R.partDim hR S = ∑ v ∈ T, if v ∈ S then R.dimension v else 0 := by
  apply Finset.sum_subset
  · intro v hv
    exact hT (by simpa only [Set.Finite.mem_toFinset] using hv)
  · intro v _ hv
    have hz := R.dimension_eq_zero_outside_support (v:=v)
      (by simpa only [Set.Finite.mem_toFinset] using hv)
    simp [hz]

theorem sum_parts (B : Q.Bipartition) (T : Finset Q.Vert) (f : Q.Vert → ℕ) :
    (∑ v ∈ T, if v ∈ B.sources then f v else 0) +
      (∑ v ∈ T, if v ∈ B.sinks then f v else 0) = ∑ v ∈ T, f v := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : v ∈ B.sources <;> simp [h,sink_iff_not_source]

theorem sum_weight (B : Q.Bipartition) (T : Finset Q.Vert) (f : Q.Vert → ℕ) (a b : ℕ) :
    (∑ v ∈ T, negativeVertexWeight B a b v * (f v : ℤ)) =
      -positiveWeight a b (∑ v ∈ T, if v ∈ B.sources then f v else 0)
        (∑ v ∈ T, if v ∈ B.sinks then f v else 0) := by
  unfold positiveWeight
  rw [neg_sub,Nat.cast_sum,Nat.cast_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : v ∈ B.sources <;> simp [negativeVertexWeight,h,sink_iff_not_source]

variable (B : Q.Bipartition) (R : Representation Q) (hR : R.support.Finite)
    (d : Q.Vert →₀ ℕ) (hd : ∀ v, R.dimension v=d v)

include hd in
theorem support_eq : R.support = (d.support : Set Q.Vert) := by
  ext v
  simp only [mem_support_iff_dimension_pos,hd,Finset.mem_coe,Finsupp.mem_support_iff]
  omega

include hd in
theorem total_eq : R.finiteSrcDim B hR+R.finiteSnkDim B hR = supportTotalDimension d := by
  rw [finiteSrcDim,finiteSnkDim,partDim_on_finset R hR B.sources d.support
    (support_eq R d hd).le,partDim_on_finset R hR B.sinks d.support (support_eq R d hd).le,
    sum_parts]
  simp only [hd,supportTotalDimension]
  exact (Finset.sum_attach d.support (fun v => d v)).symm

include hd in
theorem subrep_parts (W : R.SubRep) (S : Set Q.Vert) :
    (SubRep.toRepresentation W).partDim (subrepFiniteSupport hR W) S =
      ∑ v ∈ d.support, if v ∈ S then Module.finrank ℂ (W.space v) else 0 := by
  exact partDim_on_finset _ _ S d.support
    ((subrep_support_subset W).trans (support_eq R d hd).le)

variable (e : ∀ v, R.Space v ≃ₗ[ℂ] KroneckerFiniteQuiverHom.Space (d v))

include hd in
theorem coordinates_size (W : R.SubRep) :
    supportSize d (KroneckerFiniteQuiverHom.toCoordinates e W) =
      (SubRep.toRepresentation W).finiteSrcDim B (subrepFiniteSupport hR W) +
      (SubRep.toRepresentation W).finiteSnkDim B (subrepFiniteSupport hR W) := by
  rw [finiteSrcDim,finiteSnkDim,subrep_parts R hR d hd,subrep_parts R hR d hd,sum_parts]
  simp only [supportSize,KroneckerFiniteQuiverHom.coordinate_subspace_dimension]
  exact Finset.sum_attach d.support (fun v => Module.finrank ℂ (W.space v))

include hd in
theorem coordinates_weight (a b : ℕ) (W : R.SubRep) :
    supportWeight d (negativeVertexWeight B a b) (KroneckerFiniteQuiverHom.toCoordinates e W) =
      -weight B a b (SubRep.toRepresentation W) (subrepFiniteSupport hR W) := by
  unfold weight
  rw [finiteSrcDim,finiteSnkDim,subrep_parts R hR d hd,subrep_parts R hR d hd,←sum_weight]
  simp only [supportWeight,KroneckerFiniteQuiverHom.coordinate_subspace_dimension]
  exact Finset.sum_attach d.support (fun v => negativeVertexWeight B a b v *
    (Module.finrank ℂ (W.space v) : ℤ))

include hd in
theorem balance_zero : supportBalance d
    (negativeVertexWeight B (R.finiteSrcDim B hR) (R.finiteSnkDim B hR)) = 0 := by
  have hsum := sum_weight B d.support (fun v => d v)
    (R.finiteSrcDim B hR) (R.finiteSnkDim B hR)
  have hs : (∑ v ∈ d.support, if v ∈ B.sources then d v else 0) = R.finiteSrcDim B hR := by
    rw [finiteSrcDim,partDim_on_finset R hR B.sources d.support (support_eq R d hd).le]
    simp only [hd]
  have ht : (∑ v ∈ d.support, if v ∈ B.sinks then d v else 0) = R.finiteSnkDim B hR := by
    rw [finiteSnkDim,partDim_on_finset R hR B.sinks d.support (support_eq R d hd).le]
    simp only [hd]
  rw [hs,ht] at hsum
  have hz : positiveWeight (R.finiteSrcDim B hR) (R.finiteSnkDim B hR)
      (R.finiteSrcDim B hR) (R.finiteSnkDim B hR)=0 := by unfold positiveWeight; ring
  rw [hz,neg_zero] at hsum
  exact (Finset.sum_attach d.support _).trans hsum

include hd in
theorem stable_iff_coordinates : Stable B R hR ↔
    0 < supportTotalDimension d ∧ FiniteSupportStable d
      (negativeVertexWeight B (R.finiteSrcDim B hR) (R.finiteSnkDim B hR))
      (KroneckerFiniteQuiverHom.inCoordinates e R.toRepresentationOn) := by
  constructor
  · rintro ⟨hn,hh⟩
    refine ⟨(total_eq B R hR d hd) ▸ hn,balance_zero B R hR d hd,?_⟩
    intro U hu hp
    obtain ⟨W,rfl⟩ := (KroneckerFiniteQuiverHom.coordinateSubrepEquiv e R.toRepresentationOn).surjective U
    change supportWeight d _ (KroneckerFiniteQuiverHom.toCoordinates e W) < 0
    change 0 < supportSize d (KroneckerFiniteQuiverHom.toCoordinates e W) at hu
    change supportSize d (KroneckerFiniteQuiverHom.toCoordinates e W) < _ at hp
    rw [coordinates_size B R hR d hd e] at hu hp
    rw [←total_eq B R hR d hd] at hp
    rw [coordinates_weight B R hR d hd e]
    exact neg_neg_of_pos (hh W hu hp)
  · rintro ⟨hn,hh⟩
    refine ⟨(total_eq B R hR d hd).symm ▸ hn,?_⟩
    intro W hW hu hp
    have h := hh.2 (KroneckerFiniteQuiverHom.toCoordinates e W)
      (by rwa [coordinates_size B R hR d hd e])
      (by rwa [coordinates_size B R hR d hd e,←total_eq B R hR d hd])
    rw [coordinates_weight B R hR d hd e] at h
    exact neg_neg_iff_pos.mp h

end KroneckerManuscriptFiniteCoordinateStability
