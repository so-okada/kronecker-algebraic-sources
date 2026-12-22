import KingWalterPoleChart

/-! Subtracting the pullback of the south restriction preserves
every positive-degree fiber value. The result restricts to zero at the south pole. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

theorem positive_to_point (X : TopCat.{0}) {n : ℕ} (hn : 0 < n) (z : Homology X n) :
    inducedQ (toPoint X) n z = 0 := by
  let Y := TopCat.of Unit
  let : FiniteDimensional ℚ (Homology Y n) := (contractible_admissible Y).1 n
  have hz : finrank ℚ (Homology Y n) = 0 :=
    (contractible_betti Y n).trans (by simp [hn.ne'])
  let : Subsingleton (Homology Y n) := (Module.finrank_zero_iff (R := ℚ)).mp hz
  exact Subsingleton.elim _ _

theorem normalize_fiber (U : Set Z) {n : ℕ} (hn : 0 < n)
    {μ : Dual ℚ (Homology (TopCat.of (suspendedFiber V)) n)}
    (he : extendsFiber A U μ) :
    ∃ a, fiberValue A U μ a ∧ ∀ z, a (inducedQ (southOver A U) n z) = 0 := by
  obtain ⟨b,hb⟩ := he
  let r := baseOver A U ≫ southOver A U
  refine ⟨b - b.comp (inducedQ r n),?_,?_⟩
  · intro x z
    let j : TopCat.of Unit ⟶ TopCat.of (poleOver A U) :=
      TopCat.ofHom (ContinuousMap.const Unit (southOver A U x))
    rw [LinearMap.sub_apply,LinearMap.comp_apply,hb x,inducedQ_comp,
      show poleAtOver A U x ≫ r = toPoint (TopCat.of (suspendedFiber V)) ≫ j from rfl,
      ← inducedQ_comp,positive_to_point _ hn,map_zero,map_zero,sub_zero]
  · intro z
    rw [LinearMap.sub_apply,LinearMap.comp_apply,inducedQ_comp,
      show southOver A U ≫ r = southOver A U from rfl,sub_self]

def shrinkPole {W U : Set Z} (h : W ⊆ U) :
    TopCat.of (poleOver A W) ⟶ TopCat.of (poleOver A U) :=
  subspaceInclusion (poleSpace A) (show poleOver A W ⊆ poleOver A U from Set.preimage_mono h)

theorem shrink_values {W U : Set Z} (h : W ⊆ U) {n : ℕ}
    {μ : Dual ℚ (Homology (TopCat.of (suspendedFiber V)) n)}
    {a : Dual ℚ (Homology (TopCat.of (poleOver A U)) n)}
    (ha : fiberValue A U μ a) (hs : ∀ z, a (inducedQ (southOver A U) n z) = 0) :
    let b := a.comp (inducedQ (shrinkPole A h) n)
    fiberValue A W μ b ∧ ∀ z, b (inducedQ (southOver A W) n z) = 0 := by
  constructor
  · intro x z
    rw [LinearMap.comp_apply,inducedQ_comp]
    exact ha ⟨x.val,h x.property⟩ z
  · intro z
    rw [LinearMap.comp_apply,inducedQ_comp,
      show southOver A W ≫ shrinkPole A h = subspaceInclusion (TopCat.of Z) h ≫ southOver A U from rfl,
      ← inducedQ_comp,hs]

end KingWalterExperiment
