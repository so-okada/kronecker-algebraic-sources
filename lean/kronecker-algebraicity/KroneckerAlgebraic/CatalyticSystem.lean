import KroneckerAlgebraic.BalanceSeries
import Mathlib.RingTheory.Algebraic.Basic

set_option autoImplicit false

/-! Polynomial substitution and an auxiliary fixed-point theorem for Lemmas 4.4 and 4.9.
An outer factor t gives coefficientwise stabilization for arbitrary index types.
For finite systems we use the algebraicity assertion of Notarantonio–Yurkevich, Theorem 1.3. -/
noncomputable section
namespace KroneckerAlgebraic
/-- Polynomial expressions for the scalar equations of Definition 4.8. -/
inductive CatalyticExpr (ι : Type) (k : ℕ) where
  | constant (p : Polynomial ℚ)
  | variable (i : ι) (d : Fin (k + 1))
  | add (a b : CatalyticExpr ι k)
  | mul (a b : CatalyticExpr ι k)

namespace CatalyticExpr
variable {ι : Type} {k : ℕ}
/-- Substitution of the divided differences into the polynomial of Definition 4.8. -/
def eval (F : ι → BalanceSeries) : CatalyticExpr ι k → BalanceSeries
  | .constant p => PowerSeries.C p
  | .variable i d => deltaIter d.val (F i)
  | .add a b => eval F a + eval F b
  | .mul a b => eval F a * eval F b

instance : Zero (CatalyticExpr ι k) := ⟨.constant 0⟩
instance : Add (CatalyticExpr ι k) := ⟨.add⟩
instance : Mul (CatalyticExpr ι k) := ⟨.mul⟩

@[simp] theorem eval_zero (F : ι → BalanceSeries) : eval F (0 : CatalyticExpr ι k) = 0 := by
  simp [eval]
@[simp] theorem eval_add (F : ι → BalanceSeries) (a b : CatalyticExpr ι k) :
    eval F (a + b) = eval F a + eval F b := rfl
@[simp] theorem eval_mul (F : ι → BalanceSeries) (a b : CatalyticExpr ι k) :
    eval F (a * b) = eval F a * eval F b := rfl

/-- A finite sum is an expression, without imposing any quotient on syntax. -/
def sum {α : Type} (xs : List α) (f : α → CatalyticExpr ι k) : CatalyticExpr ι k :=
  (xs.map f).foldr (· + ·) 0

theorem eval_sum {α : Type} (xs : List α) (f : α → CatalyticExpr ι k)
    (F : ι → BalanceSeries) :
    eval F (sum xs f) = (xs.map fun a => eval F (f a)).sum := by
  induction xs with
  | nil => simp [sum]
  | cons a xs ih => simpa [sum] using congrArg (eval F (f a) + ·) ih

end CatalyticExpr
/-- The scalar equations of Lemma 4.9, Claim 1, for a family of polynomials Q. -/
def SatisfiesSystem {ι : Type} {k : ℕ} (Q : ι → CatalyticExpr ι k)
    (F : ι → BalanceSeries) : Prop :=
  ∀ i, F i = edgeVariable * (Q i).eval F

/-- Lemma 4.4, equation (4.16). The coefficient of degree `n` depends only on input degrees ≤ n.
Divided differences act on the balance variable and do not change edge degree. -/
theorem CatalyticExpr.coeff_eval_congr {ι : Type} {k n : ℕ}
    (e : CatalyticExpr ι k) {F G : ι → BalanceSeries}
    (h : ∀ i d, d ≤ n → PowerSeries.coeff d (F i) = PowerSeries.coeff d (G i)) :
    PowerSeries.coeff n (e.eval F) = PowerSeries.coeff n (e.eval G) := by
  induction e generalizing n with
  | constant p => rfl
  | «variable» i d =>
      ext b
      simpa only [CatalyticExpr.eval, coeff_deltaIter] using
        congrArg (fun p : Polynomial ℚ => p.coeff (b + d.val)) (h i n le_rfl)
  | add a b ha hb => simp only [CatalyticExpr.eval, map_add, ha h, hb h]
  | mul a b ha hb =>
      simp only [CatalyticExpr.eval, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      rintro ⟨u, v⟩ huv
      have huv' : u + v = n := Finset.mem_antidiagonal.mp huv
      rw [ha (fun i d hd => h i d (by omega)), hb (fun i d hd => h i d (by omega))]

theorem coeff_edgeVariable_mul (f : BalanceSeries) (n : ℕ) :
    PowerSeries.coeff (n + 1) (edgeVariable * f) = PowerSeries.coeff n f := by
  simpa only [pow_one, edgeVariable] using PowerSeries.coeff_X_pow_mul f 1 n

/-- Lemma 4.4, equations (4.11)–(4.12). Agreement below s gives agreement
through s after substitution and multiplication by t. For s = 0 the
hypothesis imposes no condition. The index type may be arbitrary. -/
theorem CatalyticExpr.coeff_edge_eval_congr {ι : Type} {k s : ℕ}
    (e : CatalyticExpr ι k) {F G : ι → BalanceSeries}
    (h : ∀ i d, d < s → PowerSeries.coeff d (F i) = PowerSeries.coeff d (G i))
    (n : ℕ) (hn : n ≤ s) :
    PowerSeries.coeff n (edgeVariable * e.eval F) =
      PowerSeries.coeff n (edgeVariable * e.eval G) := by
  cases n with
  | zero => simp [edgeVariable]
  | succ n =>
    rw [coeff_edgeVariable_mul, coeff_edgeVariable_mul]
    exact e.coeff_eval_congr (fun i d hd => h i d (by omega))

/-- The outer edge factor makes every coefficient depend on strictly lower degrees. -/
theorem system_unique {ι : Type} {k : ℕ} {Q : ι → CatalyticExpr ι k}
    {F G : ι → BalanceSeries} (hF : SatisfiesSystem Q F)
    (hG : SatisfiesSystem Q G) : F = G := by
  have hc : ∀ n i, PowerSeries.coeff n (F i) = PowerSeries.coeff n (G i) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i
      rw [hF i, hG i]
      cases n with
      | zero => simp [edgeVariable]
      | succ n =>
          simp only [coeff_edgeVariable_mul]
          exact (Q i).coeff_eval_congr (fun j d hd => ih d (by omega) j)
  funext i
  exact PowerSeries.ext (fun n => hc n i)

/-- Picard approximations, starting from the zero family. -/
def systemIterate {ι : Type} {k : ℕ} (Q : ι → CatalyticExpr ι k) :
    ℕ → ι → BalanceSeries
  | 0, _ => 0
  | n + 1, i => edgeVariable * (Q i).eval (systemIterate Q n)

/-- Successive approximations agree below their iteration number. -/
theorem systemIterate_stable {ι : Type} {k : ℕ} (Q : ι → CatalyticExpr ι k)
    (s n : ℕ) (hn : n < s) (i : ι) :
    PowerSeries.coeff n (systemIterate Q (s + 1) i) =
      PowerSeries.coeff n (systemIterate Q s i) := by
  induction s generalizing n i with
  | zero => omega
  | succ s ih =>
    cases n with
    | zero => simp [systemIterate, edgeVariable]
    | succ n =>
      simp only [systemIterate, coeff_edgeVariable_mul]
      exact (Q i).coeff_eval_congr (fun j d hd => ih d (by omega) j)

/-- Each edge coefficient stabilizes after finitely many iterations. -/
theorem systemIterate_coeff {ι : Type} {k : ℕ} (Q : ι → CatalyticExpr ι k)
    (n s : ℕ) (hs : n < s) (i : ι) :
    PowerSeries.coeff n (systemIterate Q s i) =
      PowerSeries.coeff n (systemIterate Q (n + 1) i) := by
  induction s, Nat.succ_le_of_lt hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih => exact (systemIterate_stable Q s n (by omega) i).trans (ih (by omega))

/-- The stabilized coefficients define a solution without a literature input. -/
def systemSolution {ι : Type} {k : ℕ} (Q : ι → CatalyticExpr ι k)
    (i : ι) : BalanceSeries :=
  PowerSeries.mk fun n => PowerSeries.coeff n (systemIterate Q (n + 1) i)

theorem systemSolution_satisfies {ι : Type} {k : ℕ} (Q : ι → CatalyticExpr ι k) :
    SatisfiesSystem Q (systemSolution Q) := by
  intro i
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [systemSolution, systemIterate, edgeVariable]
  | succ n =>
    conv_lhs => rw [systemSolution, PowerSeries.coeff_mk]
    rw [systemIterate, coeff_edgeVariable_mul, coeff_edgeVariable_mul]
    apply (Q i).coeff_eval_congr
    intro j d hd
    simp only [systemSolution, PowerSeries.coeff_mk]
    exact systemIterate_coeff Q d (n + 1) (by omega) j

/-- Auxiliary fixed-point theorem for §4, valid for arbitrary index types. -/
theorem system_existsUnique {ι : Type} {k : ℕ} (Q : ι → CatalyticExpr ι k) :
    ∃! F : ι → BalanceSeries, SatisfiesSystem Q F :=
  ⟨systemSolution Q, systemSolution_satisfies Q,
    fun _ hF => system_unique hF (systemSolution_satisfies Q)⟩

/-- Notarantonio–Yurkevich, Theorem 1.3, for zero initial data over ℚ and no
explicit t in Q. The coefficient ring is (ℚ[u])[t]. For an empty index type the conclusion
is vacuous. At order zero the same polynomials can ignore the first differences at order one. -/
def NotarantonioYurkevich : Prop :=
  ∀ (ι : Type) [Fintype ι] (k : ℕ) (Q : ι → CatalyticExpr ι k),
    ∀ F : ι → BalanceSeries, SatisfiesSystem Q F →
      ∀ i, IsAlgebraic (Polynomial (Polynomial ℚ)) (F i)

theorem system_has_algebraic_solution (ny : NotarantonioYurkevich)
    {ι : Type} [Fintype ι] {k : ℕ} (Q : ι → CatalyticExpr ι k) :
    ∃ F : ι → BalanceSeries, SatisfiesSystem Q F ∧
      ∀ i, IsAlgebraic (Polynomial (Polynomial ℚ)) (F i) := by
  exact ⟨systemSolution Q, systemSolution_satisfies Q,
    ny ι k Q (systemSolution Q) (systemSolution_satisfies Q)⟩

theorem solution_initial_zero {ι : Type} {k : ℕ}
    {Q : ι → CatalyticExpr ι k} {F : ι → BalanceSeries}
    (hF : SatisfiesSystem Q F) (i : ι) : PowerSeries.coeff 0 (F i) = 0 := by
  rw [hF i]
  simp [edgeVariable]

end KroneckerAlgebraic
