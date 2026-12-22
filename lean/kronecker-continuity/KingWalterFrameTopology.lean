import KingWalterPoleChart
import KingWalterRecoverCoordinates

/-! A moving complex frame gives joint continuity and continuous
recovery of coordinates. Frame continuity on each fixed vector suffices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open scoped Topology

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]
    (q : X → Z) (t : X → E ≃ₗ[ℂ] V)

theorem frame_continuity_iff (hq : Continuous q)
    (ht : ∀ v, Continuous (fun z => (⟨q z,t z v⟩ : A.TotalSpace))) (s : X → E) :
    Continuous (fun z => (⟨q z,t z (s z)⟩ : A.TotalSpace)) ↔ Continuous s := by
  let f := fun z => (⟨q z,t z (s z)⟩ : A.TotalSpace)
  have local_iff (i : ι) :
      ContinuousOn f (q ⁻¹' A.baseSet i) ↔ ContinuousOn s (q ⁻¹' A.baseSet i) := by
    let U := q ⁻¹' A.baseSet i
    let e := fun z : U => (t z.val).trans (poleFrame A i (q z.val) z.property)
    let J := fun z : U => (e z).toLinearMap
    let K := fun z : U => (e z).symm.toLinearMap
    have hJ (v : E) : Continuous (fun z : U => J z v) :=
      ((A.localTriv i).continuousOn.comp_continuous ((ht v).comp (continuous_subtypeVal : Continuous (Subtype.val : U → X)))
        (fun z => (A.mem_localTriv_source i _).mpr z.property)).snd
    rw [continuousOn_iff_continuous_domRestrict,continuousOn_iff_continuous_domRestrict]
    constructor
    · intro hf
      apply continuous_recover J K hJ (fun z => (e z).symm.toContinuousLinearEquiv.continuous)
        (fun z v => (e z).symm_apply_apply v)
      exact ((A.localTriv i).continuousOn.comp_continuous hf
        (fun z => (A.mem_localTriv_source i _).mpr z.property)).snd
    · intro hs
      have he : Continuous (fun z : U => (J z).toContinuousLinearMap) := by
        rw [continuous_clm_apply]
        exact hJ
      have hg : Continuous (fun z : U => (A.localTriv i) (f z.val)) :=
        (hq.comp continuous_subtypeVal).prodMk (he.clm_apply hs)
      have hm (z : U) : f z.val ∈ (A.localTriv i).source :=
        (A.mem_localTriv_source i _).mpr z.property
      have hh := (A.localTriv i).toOpenPartialHomeomorph.continuousOn_invFun.comp_continuous hg
        (fun z => (A.localTriv i).toOpenPartialHomeomorph.map_source (hm z))
      exact hh.congr (fun z => (A.localTriv i).toOpenPartialHomeomorph.left_inv (hm z))
  have hn (x : X) : q ⁻¹' A.baseSet (A.indexAt (q x)) ∈ 𝓝 x :=
    ((A.isOpen_baseSet _).preimage hq).mem_nhds (A.mem_baseSet_at _)
  constructor
  · intro hf
    exact continuous_iff_continuousAt.mpr fun x =>
      ((local_iff _).mp hf.continuousOn).continuousAt (hn x)
  · intro hs
    exact continuous_iff_continuousAt.mpr fun x =>
      ((local_iff _).mpr hs.continuousOn).continuousAt (hn x)

theorem frame_inverse_continuous (hq : Continuous q)
    (ht : ∀ v, Continuous (fun z => (⟨q z,t z v⟩ : A.TotalSpace))) (s : X → V)
    (hs : Continuous (fun z => (⟨q z,s z⟩ : A.TotalSpace))) :
    Continuous (fun z => (t z).symm (s z)) := by
  apply (frame_continuity_iff A q t hq ht _).mp
  exact hs.congr fun z => congrArg (fun v : V => (⟨q z,v⟩ : A.TotalSpace))
    ((t z).apply_symm_apply (s z)).symm

def frameSuspension (hq : Continuous q)
    (ht : ∀ v, Continuous (fun z => (⟨q z,t z v⟩ : A.TotalSpace))) :
    TopCat.of (X × suspendedFiber E) ⟶ poleSpace A := by
  have hc : Continuous (fun p : X × suspendedFiber E =>
      (⟨q p.1,t p.1 p.2.val.1⟩ : A.TotalSpace)) :=
    (frame_continuity_iff A (fun p : X × suspendedFiber E => q p.1) (fun p => t p.1) (hq.comp continuous_fst)
      (fun v => (ht v).comp continuous_fst) (fun p => p.2.val.1)).mpr
        (continuous_subtypeVal.comp continuous_snd).fst
  exact TopCat.ofHom ⟨fun p => ⟨(⟨q p.1,t p.1 p.2.val.1⟩,p.2.val.2),
    p.2.property.imp_left (fun h he => h ((t p.1).injective (he.trans (map_zero _).symm)))⟩,
    (hc.prodMk (continuous_subtypeVal.comp continuous_snd).snd).subtype_mk _⟩

end KingWalterExperiment
