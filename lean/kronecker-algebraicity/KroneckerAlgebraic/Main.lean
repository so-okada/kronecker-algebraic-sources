import KroneckerAlgebraic.PublishedInputs
import KroneckerAlgebraic.AlgebraicRadius
import KroneckerAlgebraic.Endpoints
import KroneckerAlgebraic.NodeGrammar
import KroneckerAlgebraic.CoefficientRadius
import KroneckerAlgebraic.BalanceSpecialization
import KroneckerAlgebraic.CanonicalCounts

set_option autoImplicit false

/-! Theorem 1.1 for reduced noninteger slopes in the open run range of §6.
Canonical periodic counting uses Notarantonio–Yurkevich for the finite system.
The general rational statement is in `Results` and `Manuscript`. -/
noncomputable section
namespace KroneckerAlgebraic
open Filter KroneckerManuscriptCorollaries KroneckerManuscriptTarget KroneckerEndpointRoots
open scoped Topology
/-- Existence of an algebraic solution for the scalar system of §4. -/
theorem finite_cycle_algebraicity {m L : ℕ} (W : Fin L → Bool) (hm : 0 < m) :
    ∃ P : RDebtCountIdx m L → BalanceSeries,
      SatisfiesSystem (CycleSystem.rhs W hm) P ∧
      ∀ i, IsAlgebraic (Polynomial (Polynomial ℚ)) (P i) :=
  CycleSystem.algebraic_solution PublishedInputs.notarantonio_yurkevich W hm
/-- Lemmas 4.5 and 4.9. Algebraicity after evaluation at balance zero. -/
theorem finite_cycle_zeroBalance_algebraicity {m L : ℕ}
    (W : Fin L → Bool) (hm : 0 < m)
    {P : RDebtCountIdx m L → BalanceSeries} (hP : SatisfiesSystem (CycleSystem.rhs W hm) P)
    (i : RDebtCountIdx m L) : IsAlgebraic (Polynomial ℚ) (zeroBalance (P i)) :=
  zeroBalance_isAlgebraic
    (PublishedInputs.notarantonio_yurkevich _ m (CycleSystem.rhs W hm) P hP i)

/-- The only internal hypothesis in this assembly is the identification of
one entry for root debt zero with the actual periodic-count series. -/
theorem exp_profile_algebraic_of_cycle_counts
    (m p q : ℕ) (hm : 3 ≤ m) (hq : 1 < q)
    (hc : p.Coprime q) (hlo : 1 < (p : ℝ) / q)
    (hhi : (p : ℝ) / q < (KroneckerCurrentMechanicalNotation.Mrun m : ℝ))
    (W : Fin (p + q) → Bool) (a : Fin (p + q))
    {P : RDebtCountIdx m (p + q) → BalanceSeries}
    (hP : SatisfiesSystem (CycleSystem.rhs W (by omega)) P)
    (hcounts : zeroBalance (P (⟨0, by omega⟩, a, a)) =
      rationalEdgeSeries m p q (by omega)) :
    IsAlgebraic ℚ (Real.exp (profile m hm ((p : ℝ) / q))) := by
  apply exp_profile_algebraic_of_edgeSeries algebraic_radius_proved
    m p q hm hq hc hlo hhi
  rw [← hcounts]
  exact finite_cycle_zeroBalance_algebraicity W (by omega) hP _

/-- Lemma 6.22 in the open run range for a reduced noninteger slope p/q.
The conclusion is algebraicity of exp(F_m(p/q)) for 1 < p/q < Mrun(m). -/
theorem exp_profile_algebraic_noninteger
    (m p q : ℕ) (hm : 3 ≤ m) (hq : 1 < q)
    (hc : p.Coprime q) (hlo : 1 < (p : ℝ) / q)
    (hhi : (p : ℝ) / q < (KroneckerCurrentMechanicalNotation.Mrun m : ℝ)) :
    IsAlgebraic ℚ (Real.exp (profile m hm ((p : ℝ) / q))) :=
  exp_profile_algebraic_of_edgeSeries algebraic_radius_proved
    m p q hm hq hc hlo hhi
    (rationalEdgeSeries_algebraic PublishedInputs.notarantonio_yurkevich
      m p q (by omega) (by omega))

theorem radius_to_exponential {H : PowerSeries ℚ} {F ρ : ℝ}
    (q L : ℕ) (hq : 0 < q) (hL : 0 < L)
    (ha : IsAlgebraic (Polynomial ℚ) H)
    (hn : ∀ n, 0 ≤ PowerSeries.coeff n H) (hr : PositiveRadius H ρ)
    (he : ρ = Real.exp (-(q : ℝ) * F / (L : ℝ))) :
    IsAlgebraic ℚ (Real.exp F) :=
  exp_algebraic_of_series algebraic_radius_proved q L hq hL ha hn hr he

theorem no_endpoint_limits_of_half_algebraicity (m : ℕ) (hm : 3 ≤ m)
    (ha : IsAlgebraic ℚ (Real.exp (profile m hm (3 / 2)))) :
    (¬ ∃ l : ℝ, Tendsto (normalized m (profile m hm)) (𝓝[interior m] (lowerRoot m)) (𝓝 l)) ∧
    (¬ ∃ l : ℝ, Tendsto (normalized m (profile m hm)) (𝓝[interior m] (upperRoot m)) (𝓝 l)) :=
  no_endpoint_limits m hm PublishedInputs.gelfond_schneider ha

theorem no_endpoint_limits_of_noninteger_algebraicity (m : ℕ) (hm : 3 ≤ m)
    (hleft : IsAlgebraic ℚ (Real.exp (profile m hm (leftSlope m))))
    (hright : IsAlgebraic ℚ (Real.exp (profile m hm (rightSlope m)))) :
    (¬ ∃ l : ℝ, Tendsto (normalized m (profile m hm)) (𝓝[interior m] (lowerRoot m)) (𝓝 l)) ∧
    (¬ ∃ l : ℝ, Tendsto (normalized m (profile m hm)) (𝓝[interior m] (upperRoot m)) (𝓝 l)) :=
  no_endpoint_limits_of_centered_algebraicity m hm PublishedInputs.gelfond_schneider hleft hright

end KroneckerAlgebraic
