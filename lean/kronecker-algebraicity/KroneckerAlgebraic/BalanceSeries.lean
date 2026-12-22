import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

set_option autoImplicit false

/-! Definition 4.2 and Lemma 4.3. The balance variable u is polynomial in each edge-length coefficient.
The operator `delta` takes the coefficient of u^(e+1) to the coefficient of u^e. -/
noncomputable section
namespace KroneckerAlgebraic

/-- Definition 4.1. Edge series with polynomial balance coefficients. -/
abbrev BalanceSeries := PowerSeries (Polynomial ℚ)

/-- Definition 4.2(1). Scalar divided difference at balance zero. -/
def delta (f : BalanceSeries) : BalanceSeries :=
  PowerSeries.mk fun n => (PowerSeries.coeff n f).divX

/-- Definition 4.2(2). The codomain gives Lemma 4.3, Claim 2(b), at every
iteration order, including the order d in the proof of Lemma 4.4. -/
def deltaIter : ℕ → BalanceSeries → BalanceSeries
  | 0, f => f
  | k + 1, f => delta (deltaIter k f)

/-- Lemma 4.3, Claim 2(a). -/
@[simp] theorem coeff_delta (f : BalanceSeries) (n d : ℕ) :
    (PowerSeries.coeff n (delta f)).coeff d =
      (PowerSeries.coeff n f).coeff (d + 1) := by
  simp [delta, Polynomial.coeff_divX]

/-- Lemma 4.3, Claim 2(d). -/
@[simp] theorem coeff_deltaIter (f : BalanceSeries) (n d k : ℕ) :
    (PowerSeries.coeff n (deltaIter k f)).coeff d =
      (PowerSeries.coeff n f).coeff (d + k) := by
  induction k generalizing d with
  | zero => simp [deltaIter]
  | succ k ih => simpa [deltaIter, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (d + 1)

theorem delta_add (f g : BalanceSeries) : delta (f + g) = delta f + delta g := by
  ext n d
  simp

@[simp] theorem delta_zero : delta 0 = 0 := by
  ext n d
  simp

/-- Definition 4.2(3), equation (4.3). The scalar operator BinomDivDiff_m
has values in the coefficient ring of Lemma 4.3, Claim 2(c). -/
def balanceOperator (m : ℕ) (f : BalanceSeries) : BalanceSeries :=
  ∑ k ∈ Finset.range (m + 1), (m.choose k : BalanceSeries) * deltaIter k f

theorem coeff_balanceOperator (m n d : ℕ) (f : BalanceSeries) :
    (PowerSeries.coeff n (balanceOperator m f)).coeff d =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) *
        (PowerSeries.coeff n f).coeff (d + k) := by
  simp [balanceOperator, PowerSeries.coeff_natCast_mul]

/-- Definition 4.2. Evaluation of each polynomial coefficient at balance zero. -/
def zeroBalance : BalanceSeries →+* PowerSeries ℚ :=
  PowerSeries.map (Polynomial.evalRingHom (0 : ℚ))

@[simp] theorem coeff_zeroBalance (f : BalanceSeries) (n : ℕ) :
    PowerSeries.coeff n (zeroBalance f) = (PowerSeries.coeff n f).coeff 0 := by
  simp [zeroBalance, ← Polynomial.coeff_zero_eq_eval_zero]

def edgeVariable : BalanceSeries := PowerSeries.X
def balanceVariable : BalanceSeries := PowerSeries.C Polynomial.X

/-- Lemma 4.3, Claim 2(e), for the coefficient-defined DivDiffZero of Definition 4.2. -/
theorem delta_identity (f : BalanceSeries) :
    delta f * balanceVariable +
      PowerSeries.map Polynomial.C (zeroBalance f) = f := by
  apply PowerSeries.ext
  intro n
  simpa [delta, balanceVariable, zeroBalance, ← Polynomial.coeff_zero_eq_eval_zero] using
    Polynomial.divX_mul_X_add (PowerSeries.coeff n f)

end KroneckerAlgebraic
