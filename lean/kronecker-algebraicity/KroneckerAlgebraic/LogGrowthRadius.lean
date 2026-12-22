import KroneckerAlgebraic.PositiveRadius
import Mathlib.RingTheory.PowerSeries.Expand

set_option autoImplicit false

/-! Lemma 6.21. The convergence radius from a logarithmic coefficient limit, including
the change from one variable per period to one variable per edge. -/
noncomputable section
namespace KroneckerAlgebraic
open Filter
open scoped Topology

theorem eventually_exp_upper_of_log_growth (a : ℕ → ℝ) (F g : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hlim : Tendsto (fun n => Real.log (a n) / (n : ℝ)) atTop (𝓝 F)) (hg : F < g) :
    ∀ᶠ n : ℕ in atTop, a n ≤ Real.exp ((n : ℝ) * g) := by
  filter_upwards [hlim.eventually_lt_const hg, eventually_gt_atTop 0] with n hn hn0
  by_cases hz : a n = 0
  · rw [hz]
    positivity
  · have han : 0 < a n := lt_of_le_of_ne (ha n) (Ne.symm hz)
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hlog : Real.log (a n) < (n : ℝ) * g := by
      have := (div_lt_iff₀ hnR).mp hn
      nlinarith
    exact ((Real.log_lt_iff_lt_exp han).mp hlog).le

theorem summable_of_log_growth (a : ℕ → ℝ) (F x : ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hlim : Tendsto (fun n => Real.log (a n) / (n : ℝ)) atTop (𝓝 F))
    (hx : |x| < Real.exp (-F)) : Summable (fun n => a n * x ^ n) := by
  by_cases hx0 : x = 0
  · subst x
    exact (hasSum_single 0 (fun n hn => by simp [hn])).summable
  have hxpos : 0 < |x| := abs_pos.mpr hx0
  have hlog : F < -Real.log (|x|) := by
    have := (Real.log_lt_iff_lt_exp hxpos).mpr hx
    linarith
  obtain ⟨g, hFg, hg⟩ := exists_between hlog
  have heq : Real.exp g * |x| = Real.exp (g + Real.log (|x|)) := by
    rw [Real.exp_add, Real.exp_log hxpos]
  have hgeom : Real.exp g * |x| < 1 := by
    rw [heq, ← Real.exp_zero, Real.exp_lt_exp]
    linarith
  apply (summable_geometric_of_lt_one (by positivity) hgeom).of_norm_bounded_eventually_nat
  filter_upwards [eventually_exp_upper_of_log_growth a F g ha hlim hFg] with n hn
  rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg (ha n), Real.norm_eq_abs,
    mul_pow, ← Real.exp_natCast_mul]
  exact mul_le_mul_of_nonneg_right hn (pow_nonneg (abs_nonneg x) n)

theorem not_summable_of_log_growth (a : ℕ → ℝ) (F x : ℝ)
    (hpos : ∀ᶠ n in atTop, 0 < a n)
    (hlim : Tendsto (fun n => Real.log (a n) / (n : ℝ)) atTop (𝓝 F))
    (hx : Real.exp (-F) < x) : ¬ Summable (fun n => a n * x ^ n) := by
  have hxpos : 0 < x := (Real.exp_pos _).trans hx
  have hlog : -Real.log (x) < F := by
    have := Real.log_lt_log (Real.exp_pos (-F)) hx
    rw [Real.log_exp] at this
    linarith
  obtain ⟨g, hg, hgF⟩ := exists_between hlog
  have hgeom : 1 ≤ Real.exp g * x := by
    rw [← Real.exp_log hxpos, ← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
    linarith
  have hlower : ∀ᶠ n : ℕ in atTop, 1 ≤ a n * x ^ n := by
    filter_upwards [hpos, hlim.eventually_const_lt hgF, eventually_gt_atTop 0] with n hn hnlog hn0
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hlogn : (n : ℝ) * g < Real.log (a n) := by
      have := (lt_div_iff₀ hnR).mp hnlog
      nlinarith
    have han : Real.exp ((n : ℝ) * g) ≤ a n := by
      rw [← Real.exp_log hn]
      exact (Real.exp_le_exp.mpr hlogn.le)
    calc
      1 ≤ (Real.exp g * x) ^ n := one_le_pow₀ hgeom
      _ = Real.exp ((n : ℝ) * g) * x ^ n := by rw [mul_pow, Real.exp_natCast_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right han (pow_nonneg hxpos.le n)
  intro hs
  obtain ⟨n, hn, hn'⟩ := (hlower.and
    (hs.tendsto_atTop_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1))).exists
  exact (not_lt_of_ge hn) hn'

theorem positiveRadius_of_log_growth (H : PowerSeries ℚ) (F : ℝ)
    (ha : ∀ n, 0 ≤ PowerSeries.coeff n H)
    (hpos : ∀ᶠ n in atTop, 0 < PowerSeries.coeff n H)
    (hlim : Tendsto (fun n => Real.log ((PowerSeries.coeff n H : ℚ) : ℝ) / (n : ℝ))
      atTop (𝓝 F)) : PositiveRadius H (Real.exp (-F)) := by
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · intro x hx
    exact summable_of_log_growth _ F x (fun n => by exact_mod_cast ha n) hlim hx
  · intro x hx
    apply not_summable_of_log_growth _ F x _ hlim hx
    filter_upwards [hpos] with n hn
    exact_mod_cast hn

/-- The zero coefficients between multiples of L do not affect convergence:
expanding a series is exactly substitution of x^L in its numerical series. -/
theorem summable_expand_iff (H : PowerSeries ℚ) (L : ℕ) (hL : 0 < L) (x : ℝ) :
    Summable (fun n => ((PowerSeries.coeff n (PowerSeries.expand L hL.ne' H) : ℚ) : ℝ) * x ^ n) ↔
      Summable (fun n => ((PowerSeries.coeff n H : ℚ) : ℝ) * (x ^ L) ^ n) := by
  have hinj : Function.Injective (fun n : ℕ => L * n) :=
    fun _ _ h => Nat.mul_left_cancel hL h
  have hzero (n : ℕ) (hn : n ∉ Set.range (fun k : ℕ => L * k)) :
      ((PowerSeries.coeff n (PowerSeries.expand L hL.ne' H) : ℚ) : ℝ) * x ^ n = 0 := by
    have hd : ¬ L ∣ n := by
      rintro ⟨k, hk⟩
      exact hn ⟨k, hk.symm⟩
    rw [PowerSeries.coeff_expand_of_not_dvd L hL.ne' H hd]
    simp
  simpa only [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using
    (hinj.summable_iff hzero).symm

theorem PositiveRadius.expand {H : PowerSeries ℚ} {F : ℝ}
    (h : PositiveRadius H (Real.exp (-F))) (L : ℕ) (hL : 0 < L) :
    PositiveRadius (PowerSeries.expand L hL.ne' H) (Real.exp (-F / (L : ℝ))) := by
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have he : (Real.exp (-F / (L : ℝ))) ^ L = Real.exp (-F) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    field_simp
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · intro x hx
    apply (summable_expand_iff H L hL x).mpr
    apply h.2.1
    rw [abs_pow, ← he]
    exact pow_lt_pow_left₀ hx (abs_nonneg x) hL.ne'
  · intro x hx hs
    have hpow : Real.exp (-F) < x ^ L := by
      rw [← he]
      exact pow_lt_pow_left₀ hx (Real.exp_pos _).le hL.ne'
    exact h.2.2 _ hpow ((summable_expand_iff H L hL x).mp hs)

theorem coeff_expand_nonneg (H : PowerSeries ℚ) (L : ℕ) (hL : 0 < L)
    (ha : ∀ n, 0 ≤ PowerSeries.coeff n H) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (PowerSeries.expand L hL.ne' H) := by
  rw [PowerSeries.coeff_expand]
  split_ifs
  · exact ha _
  · exact le_refl _

end KroneckerAlgebraic
