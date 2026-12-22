import KingWalterCharacteristicExtension
import KingWalterSingularSupports

/-! The injective locus of the actual differential and formal cancellation
of a Whitney factorization on that locus. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment

open KroneckerScopedModuli

def regularPairs (Y : TopCat.{0}) : Set (squareSpace Y) := {x | x.1 ≠ x.2}

theorem virtual_restriction_zero {X Z : TopCat.{0}} (j : Z ⟶ X)
    (p : DualMultiplication) (hp : naturalProduct p)
    (s t : ℕ → TotalDual X) (k : ℕ)
    (hu : ∀ a, p Z a (pullDual j (s 0)) = a)
    (w : ℕ → TotalDual Z)
    (hw : ∀ n, (∑ i : Fin (n+1), p Z (w i.val) (pullDual j (s (n-i.val)))) =
      pullDual j (t n)) (hz : w k = 0) :
    pullDual j (virtualCoefficient (p X) s t k) = 0 := by
  let S := fun i => pullDual j (s i)
  let T := fun i => pullDual j (t i)
  have he := virtualCoefficient_unique (p Z) S T w (S 0) hu rfl hw
  rw [virtualCoefficient_pull j (p Z) (p X) (hp j) S T s t (fun _ => rfl) (fun _ => rfl),
    ← he,hz]

attribute [local instance] Classical.propDecidable

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
    {α : D.V → ℤ} (hα : degree D α = 1)

theorem differential_injective_off (x : regularPairs Y) :
    Function.Injective (differential D hz P hα x.val) := by
  let : Module.Finite ℂ ((vertexHomBundle D hz P hα).Fiber x.val) :=
    inferInstanceAs (Module.Finite ℂ (VertexSpace D))
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  exact (differential_kernel D hz P hα x.val.1 x.val.2).trans (ite_eq_right x.property)

theorem differential_rank_off (x : regularPairs Y) :
    finrank ℂ ((arrowHomBundle D hz P hα).Fiber x.val ⧸
      LinearMap.range (differential D hz P hα x.val)) < modelDimension D := by
  have h := differential_cokernel D hz P hα x.val.1 x.val.2
  rw [ite_eq_right (show x.val.1 ≠ x.val.2 from x.property)] at h
  unfold modelDimension
  change finrank ℂ ((arrowHomBundle D hz P hα).Fiber (x.val.1,x.val.2) ⧸
    LinearMap.range (differential D hz P hα (x.val.1,x.val.2))) < _
  omega

end KingWalterExperiment
