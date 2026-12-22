import KroneckerGluedRepresentation
import KroneckerDimensionedQuiverTransport
import KroneckerManuscriptCountedRepresentatives

/-! Gluing and support in §7. The stability comparison uses the full bipartition
before restriction to the support. The support isomorphism then identifies
the dimensioned quivers of the chain construction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open KroneckerManuscriptQuiverDefinitions
attribute [local instance] Classical.propDecidable Classical.decEq
namespace KroneckerManuscriptQuiverDefinitions.ZeroSumGlueData
open KroneckerDimensionedQuiverTransport KroneckerActualGluedColorTransport
variable (D : ZeroSumGlueData)

private theorem finiteSrcDim_glue (R : Representation D.toGlueData.quiver.1)
    (hR : R.support.Finite) :
    R.finiteSrcDim D.toGlueData.gluedBipartition hR =
      (∑ i : D.S.Source, Module.finrank ℂ (R.Space (.inl i))) +
        ∑ b, ∑ j : (D.T b).InternalSink, Module.finrank ℂ (R.Space (.inr ⟨b,.inl j⟩)) := by
  let : Fintype D.toGlueData.quiver.1.Vert := inferInstanceAs
    (Fintype (D.S.Source ⊕ Σ b : D.S.Sink, (D.T b).InternalSink ⊕ (D.T b).Source))
  rw [Representation.finiteSrcDim_eq]
  simp [Representation.SrcDim, Representation.dimension, GlueData.gluedBipartition,
    toGlueData, Graph.ColoredSourceTrivalentTree.bipartition, Fintype.sum_sum_type,
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro j _
  exact ite_eq_left ⟨j.val,j.property,rfl⟩

private theorem finiteSnkDim_glue (R : Representation D.toGlueData.quiver.1)
    (hR : R.support.Finite) :
    R.finiteSnkDim D.toGlueData.gluedBipartition hR =
      ∑ b, ∑ t : (D.T b).Source, Module.finrank ℂ (R.Space (.inr ⟨b,.inr t⟩)) := by
  let : Fintype D.toGlueData.quiver.1.Vert := inferInstanceAs
    (Fintype (D.S.Source ⊕ Σ b : D.S.Sink, (D.T b).InternalSink ⊕ (D.T b).Source))
  rw [Representation.finiteSnkDim_eq]
  simp [Representation.SnkDim, Representation.dimension, GlueData.gluedBipartition,
    toGlueData, Graph.ColoredSourceTrivalentTree.bipartition, Fintype.sum_sum_type,
    Fintype.sum_sigma]

/-- Definition 7.27 on the glued quiver in Lemmas 7.41(3) and 7.57(4).
The block dimensions force the glued representation to be nonzero. -/
theorem glueKingStable_iff_stable
    (hdim : ∀ b, Fintype.card (D.blocks b).Sink =
      KroneckerLinearCoverBlocks.sourceDimension (D.blocks b) + 1)
    (hD : D.Glue.support.Finite) :
    D.GlueKingStable ↔ KroneckerManuscriptBipartiteStability.Stable
      D.toGlueData.gluedBipartition D.Glue hD := by
  have hpos : 0 < D.FullSrcDim + D.FullSnkDim := by
    rw [D.total_dimension_pair hdim]
    omega
  rw [KroneckerManuscriptBipartiteStability.glue_stability_weight_iff]
  unfold KroneckerManuscriptBipartiteStability.Stable KroneckerManuscriptBipartiteStability.weight
  simp only [D.finiteSrcDim_glue, D.finiteSnkDim_glue]
  exact ⟨fun h => ⟨hpos,h⟩,fun h => h.2⟩

/-- Definition 7.64(2). The induced bipartition on the support of the glued representation. -/
def supportParts : D.supp.1.Bipartition where
  sources := {v | v.val ∈ D.toGlueData.gluedBipartition.sources}
  sinks := {v | v.val ∈ D.toGlueData.gluedBipartition.sinks}
  disjoint := Set.disjoint_left.mpr (fun _ h k =>
    Set.disjoint_left.mp D.toGlueData.gluedBipartition.disjoint h k)
  exhaustive := by
    apply Set.eq_univ_of_forall
    intro v
    have h : v.val ∈ D.toGlueData.gluedBipartition.sources ∪ D.toGlueData.gluedBipartition.sinks := by
      rw [D.toGlueData.gluedBipartition.exhaustive]
      exact Set.mem_univ _
    exact h
  source_mem e := D.toGlueData.gluedBipartition.source_mem e.val
  target_mem e := D.toGlueData.gluedBipartition.target_mem e.val

/-- Definition 7.64(2). The colored support equipped with its bipartition and vertex dimensions. -/
def dimensioned : Object := ⟨D.supp,D.supportParts,fun v => D.Glue.dimension v.val⟩

theorem support_related (A : D.Assignment) (ha : D.Realizes A) :
    related D.dimensioned (present ⟨D.model A,actualColoring A⟩) := by
  refine ⟨D.supportIso A ha,?_,fun v => (D.support_dimension A v).symm⟩
  constructor
  · intro v
    change D.parts v.val ∈ Set.range Sum.inl ↔ v.val ∈ D.toGlueData.gluedBipartition.sources
    rcases v with ⟨i|⟨j,s|t⟩,h⟩ <;>
      simp [parts,GlueData.gluedBipartition,toGlueData,Graph.ColoredSourceTrivalentTree.bipartition,
        Set.mem_range]
    exact ⟨s.val,s.property,rfl⟩
  · intro v
    change D.parts v.val ∈ Set.range Sum.inr ↔ v.val ∈ D.toGlueData.gluedBipartition.sinks
    rcases v with ⟨i|⟨j,s|t⟩,h⟩ <;>
      simp [parts,GlueData.gluedBipartition,toGlueData,Graph.ColoredSourceTrivalentTree.bipartition,
        Set.mem_range]

/-- Definition 7.64(2). The inclusion of the j-th block quiver into the colored support of the
gluing. -/
def blockInclusion (j : D.S.Sink) : (D.T j).Q.Hom D.supp where
  quiverHom := {
    vertex := fun v => D.vertices.symm (.inr ⟨j,v⟩)
    edge := fun a => D.arrows.symm (.inl ⟨j,a⟩)
    map_source := fun _ => rfl
    map_target := fun _ => rfl }
  preserves_color _ := rfl

theorem inclusion_injective (j : D.S.Sink) :
    Function.Injective (D.blockInclusion j).quiverHom.vertex ∧
    Function.Injective (D.blockInclusion j).quiverHom.edge := by
  constructor
  · intro a b h
    have e : (Sigma.mk j a : Σ k,(D.T k).Q.1.Vert) = ⟨j,b⟩ :=
      Sum.inr.inj (D.vertices.symm.injective h)
    exact eq_of_heq (Sigma.mk.inj e).2
  · intro a b h
    have e : (Sigma.mk j a : Σ k,(D.T k).Q.1.Edge) = ⟨j,b⟩ :=
      Sum.inl.inj (D.arrows.symm.injective h)
    exact eq_of_heq (Sigma.mk.inj e).2

end KroneckerManuscriptQuiverDefinitions.ZeroSumGlueData

namespace KroneckerChainSupportRealization
open KroneckerChainIncidence KroneckerChainPortColors KroneckerChainSlotAssignments
open KroneckerChainClaimTransport KroneckerMarkedRepresentationClasses KroneckerActualSlotGluing
open KroneckerChainRepresentativeIndependence KroneckerDimensionedSupportClasses
open KroneckerDimensionedQuiverTransport KroneckerManuscriptCountedRepresentatives
open KroneckerManuscriptFixedCoverCount KroneckerManuscriptSlotBounds KroneckerManuscriptSupportBound

variable {n : ℕ} {d : Block n → ℕ} {σ : ColorChoices n} (M : RepresentativeFamily d σ)

/-- Definition 7.64. Each new arrow carries the identity of the complex line. -/
@[reducible] def chainGlue : ZeroSumGlueData where
  S := sourceTrivChain n
  T j := tableTree (M j).1
  vertex e := .inr (attachment (familyAssignment M) e.val.1 e.val.2 e.property)
  color e := ((familyAssignment M).slot e.val.1 e.val.2 e.property).val.2
  vacant e := ((tableTree (M e.val.2).1).zs_vacant _ _).mpr
    ((familyAssignment M).slot e.val.1 e.val.2 e.property).property
  map _ := LinearMap.id
  nonzero := by
    intro e
    change (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ≠ 0
    intro h
    have he := congrArg (fun f : ℂ →ₗ[ℂ] ℂ => f 1) h
    simp at he

/-- Definition 7.64(2). The glued representation of the selected marked chain. -/
abbrev GlueRep : ColoredRepresentation (chainGlue M).toGlueData.quiver := (chainGlue M).Glue
/-- Definition 7.64. Marked chains and colored support quivers with vertex dimensions. -/
abbrev SuppColQuiv := (chainGlue M).supp
/-- Definition 7.64(2). The dimension of the glued representation at a vertex of its colored
support. -/
def GlueDim (v : (SuppColQuiv M).1.Vert) : ℕ := (GlueRep M).dimension v.val

theorem glueDim_pos (v : (SuppColQuiv M).1.Vert) : 0 < GlueDim M v :=
  ((GlueRep M).mem_support_iff_dimension_pos v.val).mp v.property

theorem chain_support_class :
    Quotient.mk classes (chainGlue M).dimensioned =
      classEmbedding (Quotient.mk dimensionedSetoid (gluedRepresentative M)) := by
  apply Quotient.sound
  exact (chainGlue M).support_related (familyAssignment M) ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩

variable {a : ℕ} {x : ℝ} (hx : 100000 ≤ x) (ha : ((n : ℝ) + 2) * x = a)
    (ρ : Representatives hx ha)

/-- Definition 7.64(3). The isomorphism class of the dimensioned support constructed from the
chosen representatives. -/
def geometricClass (X : Marked hx ha) : Quotient classes :=
  Quotient.mk classes (chainGlue (ρ X)).dimensioned

/-- Definition 7.64(3). The set of dimensioned support classes obtained from the chosen
representatives. -/
def SuppIsomClass := Set.range (geometricClass hx ha ρ)

theorem support_map_agrees (X : Marked hx ha) :
    geometricClass hx ha ρ X = classEmbedding (SuppClassMap hx ha ρ X).val :=
  chain_support_class (ρ X)

/-- Bijection of the two images. No choice of a preferred representative is needed. -/
def supportClassEquiv : {q // q ∈ supportClasses hx ha ρ} ≃ ↥(SuppIsomClass hx ha ρ) := by
  let f : {q // q ∈ supportClasses hx ha ρ} → ↥(SuppIsomClass hx ha ρ) :=
    fun q => ⟨classEmbedding q.val,by
      obtain ⟨X,_,h⟩ := Finset.mem_image.mp q.property
      exact ⟨X,(support_map_agrees hx ha ρ X).trans (congrArg classEmbedding h)⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => Subtype.ext (classEmbedding.injective
    (congrArg Subtype.val h)),?_⟩
  rintro ⟨_,X,rfl⟩
  exact ⟨SuppClassMap hx ha ρ X,Subtype.ext (support_map_agrees hx ha ρ X).symm⟩

end KroneckerChainSupportRealization
