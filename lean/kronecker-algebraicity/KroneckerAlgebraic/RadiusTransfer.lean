import KroneckerAlgebraic.Separation
import KroneckerAlgebraic.BalanceSeries

set_option autoImplicit false

/-! Lemmas 5.5 and 6.22. The radius-to-exponential step uses only integer powers. In particular,
there is no choice of a complex branch of a fractional power. -/
noncomputable section
namespace KroneckerAlgebraic

/-- Finite positive radius condition for rational coefficients (Definition 5.1 and Lemma 5.2).
It requires summability for |x| < ρ and divergence for x > ρ. -/
def PositiveRadius (H : PowerSeries ℚ) (ρ : ℝ) : Prop :=
  0 < ρ ∧
  (∀ x : ℝ, |x| < ρ → Summable (fun n => ((PowerSeries.coeff n H : ℚ) : ℝ) * x ^ n)) ∧
  (∀ x : ℝ, ρ < x → ¬ Summable (fun n => ((PowerSeries.coeff n H : ℚ) : ℝ) * x ^ n))

/-- Lemma 5.5. Algebraicity of a finite positive radius for nonnegative rational coefficients. -/
def AlgebraicRadius : Prop :=
  ∀ (H : PowerSeries ℚ) (ρ : ℝ),
    IsAlgebraic (Polynomial ℚ) H →
    (∀ n, 0 ≤ PowerSeries.coeff n H) → PositiveRadius H ρ → IsAlgebraic ℚ ρ

theorem exp_algebraic_of_radius {F ρ : ℝ} (q L : ℕ)
    (hq : 0 < q) (hL : 0 < L) (hρ : IsAlgebraic ℚ ρ)
    (he : ρ = Real.exp (-(q : ℝ) * F / (L : ℝ))) :
    IsAlgebraic ℚ (Real.exp F) := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hp : (Real.exp F) ^ q = (ρ ^ L)⁻¹ := by
    rw [he, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_neg]
    congr 1
    field_simp
  apply IsAlgebraic.of_pow hq
  rw [hp]
  exact (hρ.pow L).inv

theorem exp_algebraic_of_series (ar : AlgebraicRadius)
    {H : PowerSeries ℚ} {F ρ : ℝ} (q L : ℕ) (hq : 0 < q) (hL : 0 < L)
    (ha : IsAlgebraic (Polynomial ℚ) H)
    (hn : ∀ n, 0 ≤ PowerSeries.coeff n H) (hr : PositiveRadius H ρ)
    (he : ρ = Real.exp (-(q : ℝ) * F / (L : ℝ))) :
    IsAlgebraic ℚ (Real.exp F) :=
  exp_algebraic_of_radius q L hq hL (ar H ρ ha hn hr) he

/-- Edge variable t, period ENENN, source denominator two, edge length five. -/
theorem three_half_radius_transfer {F ρ : ℝ} (hρ : IsAlgebraic ℚ ρ)
    (he : ρ = Real.exp (-2 * F / 5)) : IsAlgebraic ℚ (Real.exp F) := by
  exact exp_algebraic_of_radius 2 5 (by omega) (by omega) hρ he

end KroneckerAlgebraic
