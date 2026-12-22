import KingWalterProductFiber
import KingWalterVertexEvaluation

/-! Detection in degree zero by vertices of singular simplices.
The base and fiber need no local connectivity hypotheses. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open scoped Simplicial

theorem fiber_zero (F : Type) [TopologicalSpace F] : fiberDetection F 0 := by
  intro X _ a _ ha
  let Y := TopCat.of (X × F)
  let c : TotalDual Y := Pi.single 0 a
  have hc : c 0 = a := Pi.single_eq_same _ _
  have h (x : X) : pullDual (atFiber X F x) c = 0 := by
    funext n
    apply LinearMap.ext
    intro z
    change c n (inducedQ (atFiber X F x) n z) = 0
    by_cases he : n = 0
    · subst n
      rw [hc]
      exact ha x z
    · rw [show c n = 0 by simp [c,he]]
      rfl
  have he : c 0 = (0 : TotalDual Y) 0 := by
    apply vertexEval_ext
    intro σ
    let f := Y.toSSetObjEquiv _ σ
    let x := (f default).1
    let τ : simplicesQ (TopCat.of F) 0 :=
      ((TopCat.of F).toSSetObjEquiv _).symm ⟨fun t => (f t).2,f.continuous.snd⟩
    have hs : (TopCat.toSSet.map (atFiber X F x)).app _ τ = σ := by
      apply (Y.toSSetObjEquiv _).injective
      apply ContinuousMap.ext
      intro t
      apply Prod.ext
      · change (f default).1 = (f t).1
        rw [Subsingleton.elim t default]
      · change ((TopCat.of F).toSSetObjEquiv _ τ) t = (f t).2
        unfold τ
        rw [Equiv.apply_symm_apply]
        rfl
    rw [← hs,← vertexEval_natural,← vertexEval_natural,h,map_zero]
  exact hc.symm.trans he

end KingWalterExperiment
