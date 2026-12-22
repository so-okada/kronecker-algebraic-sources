import KroneckerAlgebraic.NotarantonioYurkevich.Linearization
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# The two variables of a balance series

The coefficient of `t^n u^b` in `BalanceSeries` becomes the coefficient
of `u^b t^n` in `ℚ[[t]][[u]]`. The map preserves the products by
interchanging the two finite convolution sums. The subring of boundary
series maps to constants in `u`.
-/

set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.NY

abbrev DoubleSeries := PowerSeries ScalarSeries

theorem scalar_complete :
    IsAdicComplete (IsLocalRing.maximalIdeal ScalarSeries) ScalarSeries := by
  rw [PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

/-- The coefficientwise inclusion from polynomial to completed balance dependence. -/
def swapSeries : BalanceSeries →+* DoubleSeries where
  toFun f := PowerSeries.mk fun b =>
    PowerSeries.mk fun n => (PowerSeries.coeff n f).coeff b
  map_add' f g := by ext b n; simp
  map_zero' := by ext b n; simp
  map_one' := by
    ext b n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs <;> simp_all [Polynomial.coeff_one, PowerSeries.coeff_one]
  map_mul' f g := by
    ext b n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff,
      Polynomial.coeff_mul, map_sum]
    rw [Finset.sum_comm]

theorem swap_embed (z : ScalarSeries) :
    swapSeries (embed z) = PowerSeries.C z := by
  ext b n
  simp only [swapSeries, embed, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_map, Polynomial.coeff_C, PowerSeries.coeff_C]
  split <;> simp

theorem embed_C (q : ℚ) :
    embed (PowerSeries.C q) = PowerSeries.C (Polynomial.C q) := by
  simp [embed]

theorem embed_X : embed PowerSeries.X = edgeVariable := by
  simp [edgeVariable, embed]

theorem swap_edge : swapSeries edgeVariable = PowerSeries.C PowerSeries.X := by
  rw [← embed_X, swap_embed]

theorem swap_balance : swapSeries balanceVariable = PowerSeries.X := by
  ext b n
  simp only [swapSeries, balanceVariable, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_X]
  split_ifs <;> simp_all [Polynomial.coeff_X, PowerSeries.coeff_one]

/-- Reduction modulo `t` in the coefficient ring of the outer series in `u`. -/
def reduceT := PowerSeries.map (IsLocalRing.residue ScalarSeries)

theorem reduce_edge : reduceT (swapSeries edgeVariable) = 0 := by
  rw [swap_edge, reduceT, PowerSeries.map_C]
  have hx : IsLocalRing.residue ScalarSeries PowerSeries.X = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [hx, map_zero]

theorem reduce_balance : reduceT (swapSeries balanceVariable) = PowerSeries.X := by
  rw [swap_balance, reduceT, PowerSeries.map_X]

/-- A derivation killing `u` and rational constants kills every polynomial in `u`. -/
theorem diff_constants {R : Type} [CommRing R] {f : BalanceSeries →+* R}
    (D : Diff f) (hu : D balanceVariable = 0)
    (hc : ∀ a : ℚ, D (PowerSeries.C (Polynomial.C a)) = 0) :
    ∀ p, D (PowerSeries.C p) = 0 := by
  intro p
  induction p using Polynomial.induction_on with
  | C a => exact hc a
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, D.mul, ih, show D (PowerSeries.C Polynomial.X) = 0 from hu,
      mul_zero, mul_zero, add_zero]

end KroneckerAlgebraic.NY
