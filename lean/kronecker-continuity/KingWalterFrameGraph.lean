import KingWalterFrameTopology
import KingWalterHeightChart

/-! The chart lift of a section and the two polar graphs use
one continuous frame. The lift retains every nonzero fiber pairing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
  (q : X ⟶ TopCat.of Z) (s : X → V)
  (hs : Continuous (fun x => (⟨q x,s x⟩ : A.TotalSpace))) (U : Set X)
  (t : U → E ≃ₗ[ℂ] V)
  (ht : ∀ e, Continuous (fun p : U => (⟨q p.val,t p e⟩ : A.TotalSpace)))

def frameGraph (ht : ∀ e, Continuous (fun p : U => (⟨q p.val,t p e⟩ : A.TotalSpace))) :
    TopCat.of (U × suspendedFiber E) ⟶ poleSpace A :=
  frameSuspension A (fun p : U => q p.val) t
    (q.hom.continuous.comp continuous_subtypeVal) ht

def frameValue (hs : Continuous (fun x => (⟨q x,s x⟩ : A.TotalSpace))) (U : Set X)
    (t : U → E ≃ₗ[ℂ] V)
    (ht : ∀ e, Continuous (fun p : U => (⟨q p.val,t p e⟩ : A.TotalSpace))) : C(U,E) :=
  ⟨fun p => (t p).symm (s p.val),
    frame_inverse_continuous A (fun p : U => q p.val) t
      (q.hom.continuous.comp continuous_subtypeVal) ht (fun p => s p.val)
      (hs.comp continuous_subtypeVal)⟩

theorem frameGraph_height (w : C(X,ℝ)) (hw : ∀ x, s x = 0 → w x = 1)
    (hv : ∀ x : U, frameValue A q s hs U t ht x = 0 → w x.val = 1)
    (a : ℝ) (ha : a ≠ 0) :
    inclusionQ X U ≫ sectionHeight A q s hs w hw a ha =
      sideGraph U (frameValue A q s hs U t ht) w hv a ha ≫
        inclusionQ _ (localSide U E a) ≫ frameGraph A q U t ht := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun v : V => (⟨q x.val,v⟩ : A.TotalSpace))
      ((t x).apply_symm_apply (s x.val)).symm
  · rfl

theorem frameGraph_nonzero (p : U) (n : ℕ) (d : Dual ℚ (Homology (poleSpace A) n))
    (hd : ∃ z, d (inducedQ (poleAt A (q p.val)) n z) = 1) :
    d.comp (inducedQ (atFiber (TopCat.of U) (suspendedFiber E) p ≫ frameGraph A q U t ht) n) ≠ 0 := by
  let e := (t p).symm
  let j : TopCat.of (suspendedFiber V) ⟶ TopCat.of (suspendedFiber E) :=
    TopCat.ofHom ⟨fun y => ⟨(e y.val.1,y.val.2),y.property.imp_left (fun h h' =>
      h (e.injective (h'.trans (map_zero e).symm)))⟩,
      ((e.toContinuousLinearEquiv.continuous.comp continuous_subtypeVal.fst).prodMk
        continuous_subtypeVal.snd).subtype_mk _⟩
  have hj : j ≫ atFiber (TopCat.of U) (suspendedFiber E) p ≫ frameGraph A q U t ht =
      poleAt A (q p.val) := by
    apply TopCat.ext
    intro y
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun v : V => (⟨q p.val,v⟩ : A.TotalSpace))
        ((t p).apply_symm_apply y.val.1)
    · rfl
  obtain ⟨z,hz⟩ := hd
  intro h
  have he := DFunLike.congr_fun h (inducedQ j n z)
  rw [LinearMap.comp_apply,inducedQ_comp,hj,hz] at he
  exact one_ne_zero he

end KingWalterExperiment
