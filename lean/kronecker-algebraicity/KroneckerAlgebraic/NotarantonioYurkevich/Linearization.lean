import KroneckerAlgebraic.CatalyticSystem
import KroneckerAlgebraic.NotarantonioYurkevich.Differentials

/-!
# Linearization in the first differences and boundary values

Use `KroneckerAlgebraic.delta_identity` to write `F = u H + Z`. Differentiate
the finite polynomial expressions in `CatalyticSystem` by induction on their
syntax. The two matrices act on `D H` and `D Z` for any derivation relative
to any evaluation homomorphism, including maps to rings with nilpotents.
-/

set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.NY
open Matrix

abbrev ScalarSeries := PowerSeries ℚ

/-- Inclusion of series independent of the balance variable. -/
def embed : ScalarSeries →+* BalanceSeries := PowerSeries.map Polynomial.C

theorem embed_injective : Function.Injective embed := by
  intro a b h
  apply PowerSeries.ext
  intro n
  apply Polynomial.C_injective
  simpa [embed] using congrArg (PowerSeries.coeff n) h

variable {ι : Type} [DecidableEq ι]

/-- A partial derivative with variation `a` in `F j` and `b` in `Δ F j`. -/
def partialQ (F : ι → BalanceSeries) (a b : BalanceSeries) (j : ι) :
    CatalyticExpr ι 1 → BalanceSeries
  | .constant _ => 0
  | .variable l d => if l = j then (if d.val = 0 then a else b) else 0
  | .add r s => partialQ F a b j r + partialQ F a b j s
  | .mul r s => r.eval F * partialQ F a b j s + s.eval F * partialQ F a b j r

variable [Fintype ι] {R : Type} [CommRing R] {f : BalanceSeries →+* R}
    (F : ι → BalanceSeries) (D : Diff f)

/-- The derivative with respect to `H` of `Z + u H - t Q(u, Z + u H, H)`. -/
def matrixH (Q : ι → CatalyticExpr ι 1) (F : ι → BalanceSeries) :
    Matrix ι ι BalanceSeries :=
  Matrix.of fun i j => (if i = j then balanceVariable else 0) -
    edgeVariable * partialQ F balanceVariable 1 j (Q i)

/-- The derivative with respect to `Z` of `Z + u H - t Q(u, Z + u H, H)`. -/
def matrixZ (Q : ι → CatalyticExpr ι 1) (F : ι → BalanceSeries) :
    Matrix ι ι BalanceSeries :=
  Matrix.of fun i j => (if i = j then 1 else 0) -
    edgeVariable * partialQ F 1 0 j (Q i)

omit [DecidableEq ι] [Fintype ι] in
theorem diff_F (hC : ∀ p, D (PowerSeries.C p) = 0) (j : ι) :
    D (F j) = f balanceVariable * D (delta (F j)) + D (embed (zeroBalance (F j))) := by
  have he := congrArg D (delta_identity (F j))
  rw [map_add, D.mul, balanceVariable, hC, mul_zero, zero_add] at he
  exact he.symm

theorem diff_expr (hC : ∀ p, D (PowerSeries.C p) = 0) (e : CatalyticExpr ι 1) :
    D (e.eval F) =
      (∑ j, f (partialQ F balanceVariable 1 j e) * D (delta (F j))) +
      (∑ j, f (partialQ F 1 0 j e) * D (embed (zeroBalance (F j)))) := by
  induction e with
  | constant p => simp [CatalyticExpr.eval, hC, partialQ]
  | «variable» i d =>
      fin_cases d
      · simpa [partialQ, CatalyticExpr.eval, deltaIter, apply_ite f, ite_mul] using diff_F F D hC i
      · simp [partialQ, CatalyticExpr.eval, deltaIter, apply_ite f, ite_mul]
  | add r s hr hs =>
      simp only [CatalyticExpr.eval, partialQ, map_add, hr, hs, add_mul, Finset.sum_add_distrib]
      ring
  | mul r s hr hs =>
      simp only [CatalyticExpr.eval, partialQ, D.mul, map_add, map_mul, hr, hs,
        add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

/-- The equation `A D(H) + B D(Z) = 0` for a derivation annihilating `ℚ[u,t]`. -/
theorem linearized (Q : ι → CatalyticExpr ι 1) (hF : SatisfiesSystem Q F)
    (hC : ∀ p, D (PowerSeries.C p) = 0) (ht : D edgeVariable = 0) :
    f.mapMatrix (matrixH Q F) *ᵥ (fun j => D (delta (F j))) +
    f.mapMatrix (matrixZ Q F) *ᵥ (fun j => D (embed (zeroBalance (F j)))) = 0 := by
  funext i
  have he := congrArg D (hF i)
  rw [diff_F F D hC i, D.mul, ht, mul_zero, add_zero, diff_expr F D hC, mul_add] at he
  simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, RingHom.mapMatrix_apply,
    Matrix.map_apply, matrixH, matrixZ, Matrix.of_apply, map_sub, map_mul, sub_mul,
    mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [apply_ite f, map_zero, map_one, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  linear_combination he

theorem map_matrixH (Q : ι → CatalyticExpr ι 1) (f : BalanceSeries →+* R)
    (ht : f edgeVariable = 0) :
    f.mapMatrix (matrixH Q F) = f balanceVariable • (1 : Matrix ι ι R) := by
  ext i j
  by_cases hij : i = j <;>
    simp [RingHom.mapMatrix_apply, matrixH, hij, ht]

theorem map_matrixZ (Q : ι → CatalyticExpr ι 1) (f : BalanceSeries →+* R)
    (ht : f edgeVariable = 0) :
    f.mapMatrix (matrixZ Q F) = 1 := by
  ext i j
  by_cases hij : i = j <;>
    simp [RingHom.mapMatrix_apply, matrixZ, Matrix.one_apply, hij, ht]

end KroneckerAlgebraic.NY
