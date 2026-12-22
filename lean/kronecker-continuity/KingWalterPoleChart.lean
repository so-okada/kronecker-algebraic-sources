import KingWalterPolePatch

/-! A product description over each chart. Both directions retain
the real coordinate. Complex frame invariance gives a uniform fiber class. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

variable (U : Set Z) (i : ι) (h : U ⊆ A.baseSet i)

def poleCoordinate (h : U ⊆ A.baseSet i) :
    TopCat.of (poleOver A U) ⟶ TopCat.of (suspendedFiber V) := by
  let b := fun p : poleOver A U => p.val.val.1
  have hb : Continuous b := (continuous_subtypeVal.comp continuous_subtypeVal).fst
  have hc : Continuous (fun p => (A.localTriv i) (b p)) :=
    (A.localTriv i).continuousOn.comp_continuous hb
      (fun p => (A.mem_localTriv_source i _).mpr (h p.property))
  let e := fun p : poleOver A U => poleFrame A i (b p).1 (h p.property)
  have hn (p : poleOver A U) : e p ((b p).2 : V) ≠ 0 ∨ p.val.val.2 ≠ 0 :=
    p.val.property.imp_left (fun hv he => hv ((e p).injective (he.trans (map_zero _).symm)))
  exact TopCat.ofHom ⟨fun p => ⟨(e p ((b p).2 : V),p.val.val.2),hn p⟩,
    (hc.snd.prodMk (continuous_subtypeVal.comp continuous_subtypeVal).snd).subtype_mk _⟩

def poleToProduct (h : U ⊆ A.baseSet i) :
    TopCat.of (poleOver A U) ⟶ TopCat.of (U × suspendedFiber V) :=
  TopCat.ofHom ((baseOver A U).hom.prodMk (poleCoordinate A U i h).hom)

def poleFromProduct (h : U ⊆ A.baseSet i) :
    TopCat.of (U × suspendedFiber V) ⟶ TopCat.of (poleOver A U) := by
  let b := fun p : U × suspendedFiber V => (p.1.val,p.2.val.1)
  have hb : Continuous b := (continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd).fst
  have hc : Continuous (fun p => (A.localTriv i).toOpenPartialHomeomorph.symm (b p)) :=
    (A.localTriv i).toOpenPartialHomeomorph.symm.continuousOn.comp_continuous hb
      (fun p => (A.mem_localTriv_target i _).mpr (h p.1.property))
  let e := fun x : U => (poleFrame A i x.val (h x.property)).symm
  have hn (p : U × suspendedFiber V) : e p.1 p.2.val.1 ≠ 0 ∨ p.2.val.2 ≠ 0 :=
    p.2.property.imp_left (fun hv he => hv ((e p.1).injective (he.trans (map_zero _).symm)))
  let u := fun p : U × suspendedFiber V =>
    (⟨(⟨p.1.val,e p.1 p.2.val.1⟩,p.2.val.2),hn p⟩ : poleSpace A)
  have hu : Continuous u := (hc.prodMk (continuous_subtypeVal.comp continuous_snd).snd).subtype_mk _
  exact TopCat.ofHom ⟨fun p => ⟨u p,p.1.property⟩,hu.subtype_mk _⟩

theorem pole_product_retract :
    poleToProduct A U i h ≫ poleFromProduct A U i h = 𝟙 (TopCat.of (poleOver A U)) := by
  apply TopCat.ext
  rintro ⟨⟨⟨⟨x,v⟩,t⟩,hp⟩,hx⟩
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (congrArg (fun w : V => (⟨x,w⟩ : A.TotalSpace))
    ((poleFrame A i x (h hx)).symm_apply_apply (v : V))) rfl

theorem pole_product_south :
    atLevel (TopCat.of U) (southPoint V) ≫ poleFromProduct A U i h = southOver A U := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.ext (congrArg (fun w : V => (⟨x.val,w⟩ : A.TotalSpace))
    (map_zero (poleFrame A i x.val (h x.property)).symm)) rfl

include h in
theorem extendsFiber_chart [FiniteDimensional ℂ V] {n : ℕ}
    (μ : Dual ℚ (Homology (TopCat.of (suspendedFiber V)) n)) : extendsFiber A U μ := by
  refine ⟨μ.comp (inducedQ (poleCoordinate A U i h) n),?_⟩
  intro x z
  rw [LinearMap.comp_apply,inducedQ_comp,
    show poleAtOver A U x ≫ poleCoordinate A U i h =
      changeSuspension (poleFrame A i x.val (h x.property)) from rfl,
    suspension_frame_homology]

end KingWalterExperiment
