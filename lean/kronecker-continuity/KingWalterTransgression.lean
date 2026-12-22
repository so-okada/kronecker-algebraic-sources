import KingWalterSuspensionSides
import KingWalterContractFiber

/-! Read a positive-degree functional on the suspended fiber on its
Mayer–Vietoris boundary, then remove the height coordinate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev suspensionBoundary (E : Type) [NormedAddCommGroup E] (n : ℕ) :=
  mvBoundary (TopCat.of (suspendedFiber E)) (polarSide E 1) (polarSide E (-1))
    (polarSide_open E 1) (polarSide_open E (-1)) (polarSide_cover E) n

theorem transgress_suspension (n : ℕ)
    (μ : Dual ℚ (Homology (TopCat.of (suspendedFiber E)) (n+1))) :
    ∃ ν : Dual ℚ (Homology (TopCat.of (nonzeroVectors E)) n),
      (∀ z, ν (inducedQ (dropHeight E) n (suspensionBoundary E n z)) = μ z) ∧
      (μ ≠ 0 → ν ≠ 0) := by
  let S := polarSide E 1
  let T := polarSide E (-1)
  let : ContractibleSpace S := polarSide_contractible E 1 one_ne_zero
  let : ContractibleSpace T := polarSide_contractible E (-1) (neg_ne_zero.mpr one_ne_zero)
  have hz (X : TopCat.{0}) [ContractibleSpace X] (x : Homology X (n+1)) : x = 0 :=
    (inducedQ_id X (n+1) x).symm.trans (contractible_image_zero (𝟙 X) _ _
      (positive_to_point X (Nat.succ_pos _) x))
  obtain ⟨b,hb⟩ := factor_connecting (TopCat.of (suspendedFiber E)) S T
    (polarSide_open E 1) (polarSide_open E (-1)) (polarSide_cover E) n μ
    (fun x => by rw [hz (TopCat.of S) x,map_zero,map_zero])
    (fun y => by rw [hz (TopCat.of T) y,map_zero,map_zero])
  let ν := b.comp (inducedQ (equatorMap E) n)
  have h (z) : ν (inducedQ (dropHeight E) n (suspensionBoundary E n z)) = μ z := by
    unfold ν
    rw [LinearMap.comp_apply,equator_retract]
    exact hb z
  refine ⟨ν,h,fun hm hv => hm ?_⟩
  apply LinearMap.ext
  intro z
  rw [← h,hv]
  rfl

end KingWalterExperiment
