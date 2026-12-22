import KingWalterContractFiber
import KingWalterMVFactor

/-! The overlap of the two product opens and its projection.
Boundaries have zero projection to the base. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable (X : TopCat.{0}) {F G : Type} [TopologicalSpace F] [TopologicalSpace G]
  (U V : Set F)

def zipOverlap :
    TopCat.of (X × (U ∩ V : Set F)) ⟶ TopCat.of (overSide X U ∩ overSide X V : Set (X × F)) :=
  TopCat.ofHom ⟨fun p => ⟨(p.1,p.2.val),p.2.property⟩,
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩

def unzipOverlap :
    TopCat.of (overSide X U ∩ overSide X V : Set (X × F)) ⟶ TopCat.of (X × (U ∩ V : Set F)) :=
  TopCat.ofHom ⟨fun p => (p.val.1,⟨p.val.2,p.property⟩),
    continuous_subtypeVal.fst.prodMk (continuous_subtypeVal.snd.subtype_mk _)⟩

theorem overlap_boundary_zero
    (ho : IsOpen (overSide X U)) (hv : IsOpen (overSide X V))
    (hc : ∀ z : X × F, z ∈ overSide X U ∨ z ∈ overSide X V)
    (n : ℕ) (z : Homology (TopCat.of (X × F)) (n+1)) :
    inducedQ (toBase X (U ∩ V : Set F)) n (inducedQ (unzipOverlap X U V) n
      (mvBoundary _ (overSide X U) (overSide X V) ho hv hc n z)) = 0 := by
  let W := TopCat.of (X × F)
  have hz := ((boundary_range W (overSide X U) (overSide X V) ho hv hc n _).mp ⟨z,rfl⟩).1
  rw [inducedQ_comp,show unzipOverlap X U V ≫ toBase X (U ∩ V : Set F) =
    overlapLeft W (overSide X U) (overSide X V) ≫ sideProjection X U from rfl,
    ← inducedQ_comp,hz,map_zero]

def productAction (e : C(F,G)) : TopCat.of (X × F) ⟶ TopCat.of (X × G) :=
  TopCat.ofHom ⟨fun p => (p.1,e p.2),continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩

theorem fiberDetection_homeo (e : F ≃ₜ G) {n : ℕ} (hg : fiberDetection G n) :
    fiberDetection F n := by
  intro B p a hp ha
  let f : C(G,F) := ⟨e.symm,e.symm.continuous⟩
  let g : C(F,G) := ⟨e,e.continuous⟩
  let m := productAction B f
  let l := productAction B g
  have hm : atLevel B (e p) ≫ m = atLevel B p := by
    apply TopCat.ext
    intro x
    exact Prod.ext rfl (e.symm_apply_apply p)
  have hl : l ≫ m = 𝟙 (TopCat.of (B × F)) := by
    apply TopCat.ext
    intro x
    exact Prod.ext rfl (e.symm_apply_apply x.2)
  have h : a.comp (inducedQ m n) = 0 := by
    apply hg B (e p)
    · intro z
      rw [LinearMap.comp_apply,inducedQ_comp,hm,hp]
    · intro x z
      rw [LinearMap.comp_apply,inducedQ_comp,
        show atFiber B G x ≫ m = TopCat.ofHom f ≫ atFiber B F x from rfl,← inducedQ_comp,ha]
  apply LinearMap.ext
  intro z
  have he := DFunLike.congr_fun h (inducedQ l n z)
  rw [LinearMap.comp_apply,inducedQ_comp,hl,inducedQ_id] at he
  exact he

end KingWalterExperiment
