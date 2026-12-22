import KingWalterPoleNormalize

/-! On any subset of one bundle chart, fiber detection forces
agreement of two extensions normalized at the south section. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

theorem pole_chart_unique [FiniteDimensional ℂ V] (U : Set Z) (i : ι) (h : U ⊆ A.baseSet i)
    {n : ℕ} (hd : fiberDetection (suspendedFiber V) n)
    {μ : Dual ℚ (Homology (TopCat.of (suspendedFiber V)) n)}
    {a b : Dual ℚ (Homology (TopCat.of (poleOver A U)) n)}
    (ha : fiberValue A U μ a) (hs : ∀ z, a (inducedQ (southOver A U) n z) = 0)
    (hb : fiberValue A U μ b) (ht : ∀ z, b (inducedQ (southOver A U) n z) = 0) :
    a = b := by
  let m := poleFromProduct A U i h
  have he : (a - b).comp (inducedQ m n) = 0 := by
    apply hd (TopCat.of U) (southPoint V)
    · intro z
      unfold m
      rw [LinearMap.comp_apply,inducedQ_comp,pole_product_south,LinearMap.sub_apply,hs,ht,sub_self]
    · intro x z
      have hf : ∀ w, (a - b) (inducedQ (poleAtOver A U x) n w) = 0 := by
        intro w
        rw [LinearMap.sub_apply,ha x,hb x,sub_self]
      let e := (poleFrame A i x.val (h x.property)).symm
      have hj : atFiber (TopCat.of U) (suspendedFiber V) x ≫ m =
          changeSuspension e ≫ poleAtOver A U x := rfl
      rw [LinearMap.comp_apply,inducedQ_comp,hj,← inducedQ_comp,hf]
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro z
  have hz := DFunLike.congr_fun he (inducedQ (poleToProduct A U i h) n z)
  unfold m at hz
  rw [LinearMap.comp_apply,inducedQ_comp,pole_product_retract,inducedQ_id] at hz
  exact hz

end KingWalterExperiment
