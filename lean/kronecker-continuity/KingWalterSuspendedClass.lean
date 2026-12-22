import KingWalterPoleFinite
import KingWalterFiberDetection
import KingWalterPoleRank

/-! A global class in the real rank of a complex vector bundle over
a compact base. Its fiber restriction is a single normalized generator
and its south restriction vanishes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

variable [FiniteDimensional ℂ V]

theorem suspended_detection (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : fiberDetection (suspendedFiber V) (finrank ℝ V) :=
  fiberDetection_homeo (suspensionPuncture V)
    (puncture_detection (finrank ℝ V) (by rw [finrank_prod,finrank_self]))

theorem suspended_class [CompactSpace Z] (hp : 0 < finrank ℝ V) :
    let n := finrank ℝ V
    let H := Homology (TopCat.of (suspendedFiber V)) n
    ∃ c : TotalDual (poleSpace A), ∃ μ : Dual ℚ H, ∃ z : H,
      μ z = 1 ∧ finrank ℚ (Dual ℚ H) = 1 ∧
      (∀ i, i ≠ n → c i = 0) ∧
      (∀ x w, c n (inducedQ (poleAt A x) n w) = μ w) ∧
      pullDual (poleMap A (-1) (neg_ne_zero.mpr one_ne_zero)) c = 0 := by
  intro n H
  obtain ⟨hr,μ,z,hz⟩ := suspended_generator V hp
  obtain ⟨a,ha,ht⟩ := extend_pole_class A hp (suspended_detection V) μ
  let c : TotalDual (poleSpace A) := Pi.single n a
  have he : c n = a := Pi.single_eq_same _ _
  have hg (i : ℕ) (hi : i ≠ n) : c i = 0 := by simp [c,hi]
  refine ⟨c,μ,z,hz,hr,hg,?_,?_⟩
  · intro x w
    rw [he]
    exact ha x w
  · funext i
    apply LinearMap.ext
    intro w
    change c i (inducedQ (poleMap A (-1) (neg_ne_zero.mpr one_ne_zero)) i w) = 0
    by_cases hi : i = n
    · subst i
      rw [he]
      exact ht w
    · rw [hg i hi]
      rfl

end KingWalterExperiment
