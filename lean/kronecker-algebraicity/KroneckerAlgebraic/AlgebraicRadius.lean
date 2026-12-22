import KroneckerAlgebraic.AlgebraicCurve
import KroneckerAlgebraic.SeriesEvaluation
import Mathlib.Topology.Order.Monotone
/-! Series values and algebraicity of a finite positive radius (Definition 5.3 and Lemma 5.5). -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open Polynomial FormalMultilinearSeries Filter Set
open scoped Topology

/-- The value H(x) in manuscript Definition 5.3. The definition
uses `tsum`; `seriesEvaluates_realSeriesSum` supplies convergence for |x| < ρ. -/
def realSeriesSum (H : PowerSeries ℚ) (x : ℝ) : ℝ :=
  ∑' n, ((PowerSeries.coeff n H : ℚ) : ℝ) * x ^ n

theorem seriesEvaluates_realSeriesSum {H : PowerSeries ℚ} {ρ : ℝ}
    (hρ : PositiveRadius H ρ) {x : ℝ} (hx : |x| < ρ) :
    SeriesEvaluates H x (realSeriesSum H x) := (hρ.2.1 x hx).hasSum

theorem realSeriesSum_monotoneOn {H : PowerSeries ℚ} {ρ : ℝ}
    (ha : ∀ n, 0 ≤ PowerSeries.coeff n H) (hρ : PositiveRadius H ρ) :
    MonotoneOn (realSeriesSum H) (Ioo 0 ρ) := by
  intro x hx y hy hxy
  apply (hρ.2.1 x (by simpa only [abs_of_pos hx.1] using hx.2)).tsum_le_tsum
    ?_ (hρ.2.1 y (by simpa only [abs_of_pos hy.1] using hy.2))
  intro n
  apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxy n)
  exact_mod_cast ha n

/-- A local upper bound suffices for the finite left limit of a nonnegative series. -/
theorem realSeriesSum_finite_left_limit {H : PowerSeries ℚ} {ρ : ℝ}
    (ha : ∀ n, 0 ≤ PowerSeries.coeff n H) (hρ : PositiveRadius H ρ)
    (hb : ∃ B : ℝ, ∀ᶠ x in 𝓝[<] ρ, realSeriesSum H x < B) :
    ∃ h : ℝ, Tendsto (realSeriesSum H) (𝓝[<] ρ) (𝓝 h) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨u, hu, hUB⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hB
  let v := max 0 u
  have hv : v < ρ := max_lt hρ.1 hu
  have hmono : MonotoneOn (realSeriesSum H) (Ioo v ρ) :=
    (realSeriesSum_monotoneOn ha hρ).mono (fun x hx => ⟨(le_max_left 0 u).trans_lt hx.1, hx.2⟩)
  refine ⟨sSup (realSeriesSum H '' Ioo v ρ), hmono.tendsto_nhdsWithin_Ioo_left
    (nonempty_Ioo.mpr hv) ?_⟩
  refine ⟨B, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact (hUB ⟨(le_max_right 0 u).trans_lt hx.1, hx.2⟩).le

/-- Manuscript Lemma 5.5 (`lem:radius`).
Let H be an algebraic power series over ℚ with nonnegative coefficients.
If its radius of convergence is finite and positive, then that radius
is algebraic over ℚ. -/
theorem algebraic_radius_proved : AlgebraicRadius := by
  intro H ρ hH ha hρ
  by_contra ht
  obtain ⟨A, hA, hAH, hd⟩ := exists_irreducible_annihilator hH
  have hl : aeval ρ A.leadingCoeff ≠ 0 := by
    intro hz
    exact ht ⟨A.leadingCoeff, leadingCoeff_ne_zero.mpr hA.ne_zero, hz⟩
  have hroots : ∀ᶠ x in 𝓝[<] ρ, realCurve A (x, realSeriesSum H x) = 0 := by
    filter_upwards [Ioo_mem_nhdsLT hρ.1] with x hx
    exact (seriesEvaluates_realSeriesSum hρ
      (by simpa only [abs_of_pos hx.1] using hx.2)).annihilator A hAH
  obtain ⟨B, hB⟩ := realCurve_roots_eventually_bounded A ρ hl
  have hbounded : ∃ B : ℝ, ∀ᶠ x in 𝓝[<] ρ, realSeriesSum H x < B := by
    refine ⟨B, ?_⟩
    filter_upwards [hB.filter_mono nhdsWithin_le_nhds, hroots] with x hx hr
    exact hx _ hr
  obtain ⟨h, hlim⟩ := realSeriesSum_finite_left_limit ha hρ hbounded
  have hpair : Tendsto (fun x => (x, realSeriesSum H x)) (𝓝[<] ρ) (𝓝 (ρ, h)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim
  have hz : realCurve A (ρ, h) = 0 := by
    apply tendsto_nhds_unique ((realCurve_analyticAt A (ρ, h)).continuousAt.tendsto.comp hpair)
    exact tendsto_const_nhds.congr' (hroots.mono fun _ hx => hx.symm)
  obtain ⟨Φ, hΦ, heq⟩ := analytic_root_continuation (realCurve A) ρ h
    (realCurve_analyticAt A (ρ, h)) hz
    (realCurve_simple_of_transcendental A hA hd.ne' ρ h ht hz)
    (realSeriesSum H) hlim hroots
  apply no_analytic_extension_of_positiveRadius hρ ha Φ hΦ
  filter_upwards [heq] with x hx
  convert hx using 1
  exact ofScalars_sum_eq _ x

end KroneckerAlgebraic
