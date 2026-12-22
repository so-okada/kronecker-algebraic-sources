import KroneckerAlgebraic.PositiveSingularity
import KroneckerAlgebraic.RadiusTransfer

set_option autoImplicit false

/-! Lemmas 5.2 and 5.4. Relate the radius interface used by the algebraicity theorem to mathlib's
analytic radius, and apply the real-variable positive-singularity theorem. -/
noncomputable section
namespace KroneckerAlgebraic
open FormalMultilinearSeries Filter Set
open scoped NNReal ENNReal Topology

/-- Definition 5.1. The numerical and analytic radii agree for nonnegative rational coefficients. -/
theorem PositiveRadius.formal_radius {H : PowerSeries ℚ} {ρ : ℝ}
    (h : PositiveRadius H ρ) (ha : ∀ n, 0 ≤ PowerSeries.coeff n H) :
    (ofScalars ℝ (fun n => ((PowerSeries.coeff n H : ℚ) : ℝ))).radius = ENNReal.ofReal ρ := by
  let a : ℕ → ℝ := fun n => ((PowerSeries.coeff n H : ℚ) : ℝ)
  have haR (n : ℕ) : 0 ≤ a n := by
    dsimp [a]
    exact_mod_cast ha n
  apply le_antisymm
  · by_contra hle
    obtain ⟨x, hx0, hρx, hxr⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hle)
    have hxpos : 0 < x := ENNReal.ofReal_pos.mp ((bot_le : 0 ≤ ENNReal.ofReal ρ).trans_lt hρx)
    have hρxR : ρ < x := by
      exact (ENNReal.ofReal_lt_ofReal_iff hxpos).mp hρx
    have hxn : (‖x‖₊ : ℝ≥0∞) = ENNReal.ofReal x := Real.eNorm_eq_ofReal hx0
    have hxr' : (‖x‖₊ : ℝ≥0∞) < (ofScalars ℝ a).radius := by
      rw [hxn]
      exact hxr
    apply h.2.2 x hρxR
    simpa only [ofScalars_apply_eq, smul_eq_mul] using
      (ofScalars ℝ a).summable (mem_eball_zero_iff.mpr hxr')
  · apply ENNReal.le_of_forall_pos_nnreal_lt
    intro r hr0 hrρ
    have hrR : (r : ℝ) < ρ := by
      rw [← ENNReal.ofReal_coe_nnreal] at hrρ
      exact (ENNReal.ofReal_lt_ofReal_iff h.1).mp hrρ
    have hs := h.2.1 (r : ℝ) (by simpa only [abs_of_nonneg r.coe_nonneg] using hrR)
    apply (ofScalars ℝ a).le_radius_of_summable_norm
    simpa only [ofScalars_norm, Real.norm_eq_abs, abs_of_nonneg (haR _)] using hs

/-- Lemma 5.4 specialized to rational coefficients and the numerical radius predicate. -/
theorem no_analytic_extension_of_positiveRadius {H : PowerSeries ℚ} {ρ : ℝ}
    (h : PositiveRadius H ρ) (ha : ∀ n, 0 ≤ PowerSeries.coeff n H)
    (Φ : ℝ → ℝ) (hΦ : AnalyticAt ℝ Φ ρ)
    (heq : ∀ᶠ z in 𝓝[<] ρ,
      (ofScalars ℝ (fun n => ((PowerSeries.coeff n H : ℚ) : ℝ))).sum z = Φ z) : False :=
  no_analytic_extension_at_positive_radius _ ρ (fun n => by exact_mod_cast ha n)
    h.1 (h.formal_radius ha) Φ hΦ heq

end KroneckerAlgebraic
