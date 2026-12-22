import KroneckerSchofieldCharts
import KroneckerSchofieldArithmetic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.Free

/-! Polynomial parametrizations for the projection of the incidence variety. -/

noncomputable section
set_option autoImplicit false
namespace KroneckerSchofield
open Module

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {m : ℕ}

/-- Two graph coordinates and, per arrow, the map between the graphs
and the unrestricted column block on A. -/
abbrev Parameters (m : ℕ) (A : Submodule ℂ E) (B : Submodule ℂ F) :=
  ((basePlane A →L[ℂ] A) × (basePlane B →L[ℂ] B)) ×
    (Fin m → (basePlane A →L[ℂ] basePlane B) × (A →L[ℂ] F))

variable [FiniteDimensional ℂ E]
variable {A : Submodule ℂ E} {B : Submodule ℂ F}

/-- On x - f x + z, with x in X and z in A, the i-th arrow takes
the value Pᵢ x - g (Pᵢ x) + Tᵢ z. -/
def incidence (m : ℕ) (A : Submodule ℂ E) (B : Submodule ℂ F)
    (p : Parameters m A B) : Fin m → E →L[ℂ] F :=
  fun i => (graphLift p.1.2).comp ((p.2 i).1.comp (baseProj A)) +
    (p.2 i).2.comp (remainderProj p.1.1)

/-- Every parameter tuple maps the source graph into the target graph. -/
theorem incidence_graph (p : Parameters m A B) (i : Fin m) (x : basePlane A) :
    incidence m A B p i (graphLift p.1.1 x) = graphLift p.1.2 ((p.2 i).1 x) := by
  simp only [incidence, add_apply, ContinuousLinearMap.comp_apply,
    baseProj_graph, remainder_graph, map_zero, add_zero]

variable [FiniteDimensional ℂ F] in
/-- Conversely, every tuple preserving U and W occurs in the chart
indexed by any complements A and B of U and W. -/
theorem mem_incidence_range {U : Submodule ℂ E} {W : Submodule ℂ F}
    (hu : IsCompl U A) (hw : IsCompl W B) (R : Fin m → E →L[ℂ] F)
    (hinv : ∀ i x, x ∈ U → R i x ∈ W) :
    R ∈ Set.range (incidence m A B) := by
  let f := graphCoord hu
  let g := graphCoord hw
  let P := fun i => (baseProj B).comp ((R i).comp (graphLift f))
  let T := fun i => (R i).comp A.subtypeL
  refine ⟨((f,g), fun i => (P i, T i)), ?_⟩
  funext i
  apply ContinuousLinearMap.ext
  intro z
  change graphLift g (baseProj B (R i (graphLift f (baseProj A z)))) +
    R i (remainderProj f z) = R i z
  rw [graphLift_baseProj hw (hinv i _ (graphLift_mem hu _)), ← map_add, graph_decomposition]

set_option maxHeartbeats 800000 in
/-- The full parameter domain is a vector space. No rank condition
or inverse of a variable matrix occurs in the incidence map. -/
theorem differentiable_incidence (m : ℕ) (A : Submodule ℂ E) (B : Submodule ℂ F) :
    Differentiable ℂ (incidence m A B) := by
  refine (differentiable_pi (𝕜 := ℂ) (E := Parameters m A B)
    (F' := fun _ : Fin m => E →L[ℂ] F) (Φ := incidence m A B)).mpr ?_
  intro i
  unfold incidence graphLift remainderProj
  fun_prop

variable [FiniteDimensional ℂ F]

theorem clm_rank :
    finrank ℂ (E →L[ℂ] F) = finrank ℂ E * finrank ℂ F := by
  rw [← (LinearMap.toContinuousLinearMap :
    (E →ₗ[ℂ] F) ≃ₗ[ℂ] (E →L[ℂ] F)).finrank_eq, Module.finrank_linearMap]

theorem parameters_rank (m : ℕ) (A : Submodule ℂ E) (B : Submodule ℂ F) :
    finrank ℂ (Parameters m A B) =
      finrank ℂ (basePlane A) * finrank ℂ A + finrank ℂ (basePlane B) * finrank ℂ B +
      m * (finrank ℂ (basePlane A) * finrank ℂ (basePlane B) + finrank ℂ A * finrank ℂ F) := by
  simp [Parameters, Module.finrank_prod, Module.finrank_pi_fintype, clm_rank]

theorem arrows_rank (m : ℕ) :
    finrank ℂ (Fin m → E →L[ℂ] F) = m * (finrank ℂ E * finrank ℂ F) := by
  simp [Module.finrank_pi_fintype, clm_rank]

end KroneckerSchofield
