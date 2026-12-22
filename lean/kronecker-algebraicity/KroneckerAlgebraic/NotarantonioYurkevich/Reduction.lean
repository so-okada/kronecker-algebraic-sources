import KroneckerAlgebraic.CatalyticSystem
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Reduction of finite catalytic systems to first order

The target is the specialization of Notarantonio–Yurkevich, Theorem 1.3,
in `KroneckerAlgebraic.CatalyticSystem`. The weighted auxiliary variables
are those proposed in the project's 16 December 2026 proof plan, §2.
Algebraicity descends along expansion by transitivity over the image ring.
-/

set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.NY

open Polynomial in
/-- Descent along `t ↦ x^N` over a domain for every positive `N`. -/
theorem algebraic_of_expand {R : Type} [CommRing R] [IsDomain R]
    {N : ℕ} (hN : N ≠ 0) {f : PowerSeries R}
    (h : IsAlgebraic R[X] (PowerSeries.expand N hN f)) :
    IsAlgebraic R[X] f := by
  let e := Polynomial.expand R N
  have hc (r : R) : IsAlgebraic e.range (C r : R[X]) := by
    let c : e.range := ⟨C r, C r, Polynomial.expand_C N r⟩
    exact isAlgebraic_algebraMap (A := R[X]) c
  have hx : IsAlgebraic e.range (X : R[X]) := by
    apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero hN)
    let x : e.range := ⟨X ^ N, X, Polynomial.expand_X N⟩
    exact isAlgebraic_algebraMap (A := R[X]) x
  have : Algebra.IsAlgebraic e.range R[X] := by
    constructor
    intro p
    induction p using Polynomial.induction_on with
    | C r => exact hc r
    | add p q hp hq => exact hp.add hq
    | monomial n r ih => rw [pow_succ, ← mul_assoc]; exact ih.mul hx
  have he := h.restrictScalars e.range
  refine he.of_ringHom_of_comp_eq e.rangeRestrict (PowerSeries.expand N hN)
    e.rangeRestrict_surjective ?_ ?_
  · intro a b hab
    apply PowerSeries.ext
    intro n
    simpa only [PowerSeries.coeff_expand_mul] using
      congrArg (PowerSeries.coeff (N * n)) hab
  · apply RingHom.ext
    intro p
    change algebraMap R[X] (PowerSeries R) (e p) =
      PowerSeries.expand N hN (algebraMap R[X] (PowerSeries R) p)
    induction p using Polynomial.induction_on with
    | C r => simp [e, PowerSeries.algebraMap_apply', PowerSeries.expand_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n r ih =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, ih, map_mul, map_mul]
      simp [e, PowerSeries.algebraMap_apply']

variable {ι : Type} {k : ℕ}

/-- Maximum sum of divided-difference orders in a term, before cancellation. -/
def weight : CatalyticExpr ι k → ℕ
  | .constant _ => 0
  | .variable _ d => d.val
  | .add a b => max (weight a) (weight b)
  | .mul a b => weight a + weight b

/-- The extra component `none` stores the outer variable. -/
abbrev Aux (ι : Type) (k : ℕ) := Option (ι × Fin (k + 1))

def xpow : ℕ → CatalyticExpr (Aux ι k) 1
  | 0 => .constant 1
  | n + 1 => .mul (xpow n) (.variable none 0)

/-- Replace each divided difference by a new variable and balance weights at sums. -/
def homogenize : CatalyticExpr ι k → CatalyticExpr (Aux ι k) 1
  | .constant p => .constant p
  | .variable i d => .variable (some (i, d)) 0
  | .add a b =>
    .add (.mul (xpow (max (weight a) (weight b) - weight a)) (homogenize a))
         (.mul (xpow (max (weight a) (weight b) - weight b)) (homogenize b))
  | .mul a b => .mul (homogenize a) (homogenize b)

/-- The auxiliary components are `x^d (Δ^d Fᵢ)(x^(w + 1), u)` and `x`. -/
def liftFamily (w : ℕ) (F : ι → BalanceSeries) : Aux ι k → BalanceSeries
  | none => edgeVariable
  | some (i, d) => edgeVariable ^ d.val *
      PowerSeries.expand (w + 1) (by omega) (deltaIter d.val (F i))

theorem eval_xpow (w n : ℕ) (F : ι → BalanceSeries) :
    (xpow (k := k) n).eval (liftFamily w F) = edgeVariable ^ n := by
  induction n with
  | zero => simp [xpow, CatalyticExpr.eval]
  | succ n ih => simp only [xpow, CatalyticExpr.eval, ih, liftFamily,
      deltaIter, pow_succ]

/-- The transformed polynomial gains exactly the power of `x` given by its weight. -/
theorem eval_homogenize (w : ℕ) (F : ι → BalanceSeries) (a : CatalyticExpr ι k) :
    (homogenize a).eval (liftFamily w F) =
    edgeVariable ^ weight a * PowerSeries.expand (w + 1) (by omega) (a.eval F) := by
  induction a with
  | constant p => simp [homogenize, CatalyticExpr.eval, weight, PowerSeries.expand_C]
  | «variable» i d => rfl
  | add a b ha hb =>
    simp only [homogenize, CatalyticExpr.eval, eval_xpow, ha, hb, weight, map_add]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left _ _),
      ← mul_assoc (edgeVariable ^ (_ - weight b)), ← pow_add,
      Nat.sub_add_cancel (le_max_right _ _), mul_add]
  | mul a b ha hb =>
    simp only [homogenize, CatalyticExpr.eval, ha, hb, weight, map_mul, pow_add]
    ring

theorem delta_expand (w : ℕ) (f : BalanceSeries) :
    delta (PowerSeries.expand (w + 1) (by omega) f) =
      PowerSeries.expand (w + 1) (by omega) (delta f) := by
  ext n d
  rw [coeff_delta, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
  split <;> simp

theorem delta_shift (d : ℕ) (f : BalanceSeries) :
    delta (edgeVariable ^ d * f) = edgeVariable ^ d * delta f := by
  ext n b
  rw [coeff_delta, edgeVariable, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul']
  split <;> simp

/-- The equation for a positive index uses one divided difference. -/
def auxSystem (w : ℕ) (Q : ι → CatalyticExpr ι k) :
    Aux ι k → CatalyticExpr (Aux ι k) 1
  | none => .constant 1
  | some (i, ⟨0, _⟩) => .mul (xpow (w - weight (Q i))) (homogenize (Q i))
  | some (i, ⟨d + 1, hd⟩) => .variable (some (i, ⟨d, by omega⟩)) 1

/-- The weighted family satisfies the auxiliary first-order equations. -/
theorem lift_satisfies (w : ℕ) (Q : ι → CatalyticExpr ι k) (F : ι → BalanceSeries)
    (hw : ∀ i, weight (Q i) ≤ w) (h : SatisfiesSystem Q F) :
    SatisfiesSystem (auxSystem w Q) (liftFamily w F) := by
  rintro (_ | ⟨i, ⟨_ | d, hd⟩⟩)
  · simp [liftFamily, auxSystem, CatalyticExpr.eval]
  · simp only [liftFamily, pow_zero, one_mul, deltaIter, auxSystem,
      CatalyticExpr.eval, eval_xpow, eval_homogenize]
    rw [h i, map_mul, ← mul_assoc (edgeVariable ^ _), ← pow_add,
        Nat.sub_add_cancel (hw i)]
    rw [edgeVariable, PowerSeries.expand_X, pow_succ']
    ring
  · change edgeVariable ^ (d + 1) *
        PowerSeries.expand (w + 1) _ (delta (deltaIter d (F i))) =
        edgeVariable * delta (edgeVariable ^ d *
          PowerSeries.expand (w + 1) _ (deltaIter d (F i)))
    rw [delta_shift, delta_expand, pow_succ', mul_assoc]

/-- First-order systems with arbitrarily many coupled components. -/
def FirstOrder : Prop :=
  ∀ (ι : Type) [Fintype ι] (Q : ι → CatalyticExpr ι 1)
    (F : ι → BalanceSeries), SatisfiesSystem Q F →
    ∀ i, IsAlgebraic (Polynomial (Polynomial ℚ)) (F i)

/-- The weighted reduction includes order zero and the empty family. -/
theorem of_firstOrder (h₁ : FirstOrder) : NotarantonioYurkevich := by
  intro ι _ k Q F hF i
  let w := Finset.univ.sup fun j => weight (Q j)
  have hw (j : ι) : weight (Q j) ≤ w :=
    Finset.le_sup (f := fun j => weight (Q j)) (Finset.mem_univ j)
  have h := h₁ _ (auxSystem w Q) (liftFamily w F)
    (lift_satisfies w Q F hw hF) (some (i, 0))
  apply algebraic_of_expand (N := w + 1) (by omega)
  simpa [liftFamily, deltaIter] using h

end KroneckerAlgebraic.NY
