import KroneckerAlgebraic.ScalarChangeOrigin

set_option autoImplicit false

/-! Lemma 5.4. A real-variable proof of the positive-radius singularity theorem for
nonnegative scalar coefficients. No theorem about algebraic functions is used. -/
noncomputable section
namespace KroneckerAlgebraic
open FormalMultilinearSeries Filter Set
open scoped NNReal ENNReal Topology

/-- Manuscript Lemma 5.4 (`lem:positive-singularity`).
A nonnegative series of finite positive radius cannot agree to the left
of that radius with a real-analytic function defined through it. -/
theorem no_analytic_extension_at_positive_radius (a : ℕ → ℝ) (ρ : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hρ : 0 < ρ)
    (hr : (ofScalars ℝ a).radius = ENNReal.ofReal ρ)
    (Φ : ℝ → ℝ) (hΦ : AnalyticAt ℝ Φ ρ)
    (heq : ∀ᶠ z in 𝓝[<] ρ, (ofScalars ℝ a).sum z = Φ z) : False := by
  obtain ⟨q, R, hq⟩ := hΦ
  obtain ⟨ε, _, hε, hεR⟩ := ENNReal.lt_iff_exists_real_btwn.mp hq.r_pos
  have hεpos : 0 < ε := ENNReal.ofReal_pos.mp hε
  have hqε := hq.mono hε hεR.le
  obtain ⟨u, hu, heq⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp heq
  have hlow : max (max u 0) (ρ - ε / 4) < ρ := by
    exact max_lt (max_lt hu hρ) (by linarith)
  obtain ⟨x, hxlow, hxρ⟩ := exists_between hlow
  have hux : u < x := lt_of_le_of_lt (le_trans (le_max_left u 0) (le_max_left _ _)) hxlow
  have hx : 0 < x := lt_of_le_of_lt (le_trans (le_max_right u 0) (le_max_left _ _)) hxlow
  have hclose : ρ - x < ε / 4 := by
    have := lt_of_le_of_lt (le_max_right (max u 0) (ρ - ε / 4)) hxlow
    linarith
  have hxnorm : (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal x := Real.eNorm_eq_ofReal hx.le
  have hxrad : (‖x‖₊ : ℝ≥0∞) < (ofScalars ℝ a).radius := by
    rw [hxnorm, hr]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hxρ
  have hp := ((ofScalars ℝ a).hasFPowerSeriesOnBall
    (by rw [hr]; exact ENNReal.ofReal_pos.mpr hρ)).changeOrigin hxrad
  rw [zero_add] at hp
  have hnorm : (‖x - ρ‖₊ : ℝ≥0∞) = ENNReal.ofReal (ρ - x) := by
    calc
      _ = ENNReal.ofReal ‖x - ρ‖ := (ENNReal.ofReal_eq_coe_nnreal _).symm
      _ = _ := by rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hxρ), neg_sub]
  have hshift : (‖x - ρ‖₊ : ℝ≥0∞) < ENNReal.ofReal ε := by
    rw [hnorm]
    apply (ENNReal.ofReal_lt_ofReal_iff hεpos).mpr
    linarith
  have hqx := hqε.changeOrigin hshift
  rw [add_sub_cancel] at hqx
  have heqx : ∀ᶠ z in 𝓝 x, (ofScalars ℝ a).sum z = Φ z := by
    filter_upwards [Ioo_mem_nhds hux hxρ] with z hz
    exact heq hz
  have hseries := hp.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    hqx.hasFPowerSeriesAt heqx
  have hy : 0 ≤ ε / 2 := by positivity
  have hynorm : (‖ε / 2‖₊ : ℝ≥0∞) = ENNReal.ofReal (ε / 2) := Real.eNorm_eq_ofReal hy
  have hyr : (‖ε / 2‖₊ : ℝ≥0∞) < ((ofScalars ℝ a).changeOrigin x).radius := by
    rw [hseries]
    apply lt_of_lt_of_le _ hqx.r_le
    rw [hynorm, hnorm, ← ENNReal.ofReal_sub ε (sub_nonneg.mpr hxρ.le)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
    linarith
  have hbound := radius_ge_of_changeOrigin a x (ε / 2) ha hx.le hy hxrad hyr
  rw [hr, ENNReal.ofReal_le_ofReal_iff hρ.le] at hbound
  linarith

end KroneckerAlgebraic
