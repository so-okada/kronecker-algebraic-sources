import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Measure zero for differentiable images of smaller complex dimension. -/

noncomputable section
set_option autoImplicit false
namespace KroneckerSchofield
open Module MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal NNReal

section Dimension
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F]

theorem real_rank_lt (h : finrank ℂ E < finrank ℂ F) :
    finrank ℝ E < finrank ℝ F := by
  rw [← Module.finrank_mul_finrank ℝ ℂ E, ← Module.finrank_mul_finrank ℝ ℂ F]
  exact Nat.mul_lt_mul_of_pos_left h Module.finrank_pos

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

/-- Lower-dimensional Sard argument using Hausdorff dimension at the project pins. -/
theorem null_range [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {f : E → F} (hf : Differentiable ℂ f)
    (h : finrank ℂ E < finrank ℂ F) : μ (range f) = 0 := by
  let : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  have hf' : Differentiable ℝ f := hf.restrictScalars ℝ
  have hd : dimH (range f) < finrank ℝ F :=
    hf'.dimH_range_le.trans_lt (Nat.cast_lt.mpr (real_rank_lt h))
  have hac : μ ≪ μH[(finrank ℝ F : ℝ)] := absolutelyContinuous_isAddHaarMeasure μ _
  exact measure_zero_of_dimH_lt (d := (finrank ℝ F : ℝ≥0)) hac (mod_cast hd)

end Dimension
end KroneckerSchofield
