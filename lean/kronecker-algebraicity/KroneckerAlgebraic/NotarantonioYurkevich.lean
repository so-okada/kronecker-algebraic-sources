import KroneckerAlgebraic.NotarantonioYurkevich.Reduction
import KroneckerAlgebraic.NotarantonioYurkevich.Series
import KroneckerAlgebraic.NotarantonioYurkevich.Boundary

/-!
# Algebraicity of all components of a catalytic system

This module proves `KroneckerAlgebraic.NotarantonioYurkevich` from
`KroneckerAlgebraic.CatalyticSystem`. The target specializes Theorem 1.3 of
H. Notarantonio and S. Yurkevich, *Systems of Discrete Differential Equations,
Constructive Algebraicity of the Solutions*, https://doi.org/10.5070/C65265403.

For order one, apply the derivation criterion in `Differentials`. The
Weierstrass argument in `Boundary` forces the boundary derivatives to vanish.
Invertibility over the fraction field then suffices for the other derivatives.
`Reduction` treats arbitrary order. No effective degree bound is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.NY
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : ι → CatalyticExpr ι 1) (F : ι → BalanceSeries)

private theorem kernel_initial :
    (reduceT.comp swapSeries).mapMatrix (matrixH Q F) =
      (PowerSeries.X (R := IsLocalRing.ResidueField ScalarSeries)) •
        (1 : Matrix ι ι (PowerSeries (IsLocalRing.ResidueField ScalarSeries))) := by
  rw [map_matrixH F Q _ reduce_edge, RingHom.comp_apply, reduce_balance]

/-- The determinant reduces to `u^n` at `t = 0`, hence is nonzero. -/
theorem kernel_det_ne : (matrixH Q F).det ≠ 0 := by
  intro h
  have e := congrArg (reduceT.comp swapSeries) h
  rw [RingHom.map_det, kernel_initial, Matrix.det_smul, Matrix.det_one, mul_one, map_zero] at e
  exact pow_ne_zero _ PowerSeries.X_ne_zero e

/-- Restrict an arbitrary relative derivation to the boundary subring and
test the linearized equations in the Weierstrass quotient. -/
theorem diff_boundary [Nonempty ι] (hF : SatisfiesSystem Q F)
    {L : Type} [Field L] {i : BalanceSeries →+* L} (hi : Function.Injective i) (D : Diff i)
    (hc : ∀ p, D (PowerSeries.C p) = 0) (ht : D edgeVariable = 0) :
    (fun l => D (embed (zeroBalance (F l)))) = 0 := by
  have := scalar_complete
  let A := swapSeries.mapMatrix (matrixH Q F)
  let B := swapSeries.mapMatrix (matrixZ Q F)
  have hB : reduceT.mapMatrix B = 1 := map_matrixZ F Q (reduceT.comp swapSeries) reduce_edge
  refine boundary_zero A B (kernel_initial Q F) hB (hi.comp embed_injective)
    (D.comp embed) (fun l => zeroBalance (F l)) ?_
  intro R _ j φ E hC hX
  have hconst : ∀ p, (E.comp swapSeries) (PowerSeries.C p) = 0 := by
    apply diff_constants
    · rw [Diff.comp_apply, swap_balance, hX]
    · intro q
      rw [Diff.comp_apply, ← embed_C, swap_embed, hC, Diff.comp_apply, embed_C, hc, map_zero]
  have hedge : (E.comp swapSeries) edgeVariable = 0 := by
    rw [Diff.comp_apply, swap_edge, hC, Diff.comp_apply, embed_X, ht, map_zero]
  refine ⟨fun l => E (swapSeries (delta (F l))), ?_⟩
  have he := linearized F (E.comp swapSeries) Q hF hconst hedge
  simp only [Diff.comp_apply, swap_embed, hC] at he
  exact he

omit [DecidableEq ι] in
/-- Algebraicity for a coupled first-order system over ℚ[u][[t]]. -/
theorem firstOrder : FirstOrder := by
  intro ι _ Q F hF l
  classical
  have : Nonempty ι := ⟨l⟩
  apply algebraic_of_diff
  intro D hD
  have hc (p : Polynomial ℚ) : D (PowerSeries.C p) = 0 := by
    simpa [PowerSeries.algebraMap_apply'] using hD (Polynomial.C p)
  have ht : D edgeVariable = 0 := by
    simpa [edgeVariable, PowerSeries.algebraMap_apply'] using hD Polynomial.X
  have hi := IsFractionRing.injective BalanceSeries (FractionRing BalanceSeries)
  have hz := diff_boundary Q F hF hi D hc ht
  have he := linearized F D Q hF hc ht
  rw [hz, Matrix.mulVec_zero, add_zero] at he
  have hn : ((algebraMap BalanceSeries (FractionRing BalanceSeries)).mapMatrix
      (matrixH Q F)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ hi).mpr (kernel_det_ne Q F)
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hn he
  rw [diff_F F D hc l, show D (delta (F l)) = 0 from congrFun hw l,
    show D (embed (zeroBalance (F l))) = 0 from congrFun hz l, mul_zero, zero_add]

/-- Notarantonio–Yurkevich, Theorem 1.3, in the specialization used for
Lemma 4.9 of the algebraicity manuscript, including the order-zero convention. -/
theorem notarantonio_yurkevich : KroneckerAlgebraic.NotarantonioYurkevich :=
  of_firstOrder firstOrder

end KroneckerAlgebraic.NY
