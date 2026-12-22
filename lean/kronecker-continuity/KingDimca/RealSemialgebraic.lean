import RealStableOrbitDefinability
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
import TauCeti.ModelTheory.Order

/-!
Convert the experiment's real-ring definability proofs into Tau Ceti's
intrinsic semialgebraicity predicate: finite Boolean combinations of real
polynomial zero sets and positivity sets. Real projection closure is supplied
by the imported CAD proof, not by an additional hypothesis.

Tau Ceti sources are pinned at 8da081f38942c3b2b4930ac863f772106d6ef9d8.
This file proves semialgebraicity of the actual stable locus and orbit
relation. It asserts neither quotient existence nor triangulation.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open scoped KingDimcaExperiment

local instance realOrderStructure : FirstOrder.Language.order.Structure ℝ :=
  FirstOrder.Language.orderStructure ℝ

/-- The language expansion preserves the actual real field interpretation.
The imported CAD theorem discharges projection closure over ℝ. -/
theorem realRingDefinable_isSemialgebraic {σ : Type*} {P : Set ℝ}
    {S : Set (σ → ℝ)} (h : P.Definable FirstOrder.Language.ring S) :
    TauCeti.IsSemialgebraic S :=
  (h.map_expansion FirstOrder.Language.LHom.sumInl).isSemialgebraic

/-- A concrete audit target for the imported real projection instance. -/
theorem real_semialgebraic_image_tail {n : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    (h : TauCeti.IsSemialgebraic S) : TauCeti.IsSemialgebraic (Fin.tail '' S) :=
  TauCeti.HasSemialgebraicProjections.isSemialgebraic_image_tail h

variable {V A : Type} (s t : A → V) (d : V → ℕ) [Fintype V] [Fintype A]

theorem polynomialWitnessLocus_isSemialgebraic (e : V → ℕ) :
    TauCeti.IsSemialgebraic (polynomialWitnessLocus s t d e) :=
  realRingDefinable_isSemialgebraic (polynomialWitnessLocus_definable s t d e)

/-- The projected locus uses the original complex subrepresentation witness. -/
theorem subrepresentationMatrices_isSemialgebraic (e : V → ℕ) :
    TauCeti.IsSemialgebraic
      {x : RealRepresentationEntry s t d → ℝ |
        Nonempty (SubrepresentationMatrices s t d (decodeRepresentation s t d x) e)} :=
  realRingDefinable_isSemialgebraic (subrepresentationMatrices_definable s t d e)

theorem realIntertwinerLocus_isSemialgebraic :
    TauCeti.IsSemialgebraic (realIntertwinerLocus s t d) :=
  realRingDefinable_isSemialgebraic (realIntertwinerLocus_definable s t d)

/-- No balance, acyclicity, nonempty-space, or positive-dimension assumption is added. -/
theorem realStableLocus_isSemialgebraic (θ : V → ℤ) :
    TauCeti.IsSemialgebraic (realStableLocus s t d θ) :=
  realRingDefinable_isSemialgebraic (realStableLocus_definable s t d θ)

/-- This is the production orbit relation on stable families in real coordinates,
including the zero dimension vector and an empty vertex type. -/
theorem realStableOrbitLocus_isSemialgebraic (θ : V → ℤ) :
    TauCeti.IsSemialgebraic (realStableOrbitLocus s t d θ) :=
  realRingDefinable_isSemialgebraic (realStableOrbitLocus_definable s t d θ)

end KingDimcaExperiment

#print axioms TauCeti.exists_isCAD_signInvariant
#print axioms Set.Definable.isSemialgebraic
#print axioms KingDimcaExperiment.realRingDefinable_isSemialgebraic
#print axioms KingDimcaExperiment.real_semialgebraic_image_tail
#print axioms KingDimcaExperiment.polynomialWitnessLocus_isSemialgebraic
#print axioms KingDimcaExperiment.subrepresentationMatrices_isSemialgebraic
#print axioms KingDimcaExperiment.realIntertwinerLocus_isSemialgebraic
#print axioms KingDimcaExperiment.realStableLocus_isSemialgebraic
#print axioms KingDimcaExperiment.realStableOrbitLocus_isSemialgebraic
