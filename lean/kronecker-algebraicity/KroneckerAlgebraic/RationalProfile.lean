import KroneckerAlgebraic.IntegerProfile
/-! Rational algebraicity on the central interval in §6 and transport by rational powers. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open KroneckerManuscriptCorollaries KroneckerManuscriptTarget

/-- Positive rational slopes use the reduced natural numerator and denominator. -/
theorem rat_nonneg_fraction (r : ℚ) (hr : 0 ≤ (r : ℝ)) :
    (r : ℝ) = (r.num.natAbs : ℝ) / r.den := by
  have hn : 0 ≤ r.num := Rat.num_nonneg.mpr (by exact_mod_cast hr)
  rw [Rat.cast_def]
  congr 1
  have h := congrArg (fun z : ℤ => (z : ℝ))
    ((Int.natCast_natAbs r.num).trans (abs_of_nonneg hn))
  simpa only [Int.cast_natCast] using h.symm

/-- Theorem 1.1 for rational slopes throughout the closed fundamental interval. -/
theorem exp_profile_algebraic_fundamental (m : ℕ) (hm : 3 ≤ m) (r : ℚ)
    (hr : (r : ℝ) ∈ Set.Icc 1 ((m : ℝ) / 2)) :
    IsAlgebraic ℚ (Real.exp (profile m hm r)) := by
  have he := rat_nonneg_fraction r (by linarith [hr.1])
  by_cases h1 : (r : ℝ) = 1
  · rw [h1]
    exact exp_profile_one_algebraic m hm
  · have hlo : 1 < (r : ℝ) := lt_of_le_of_ne hr.1 (Ne.symm h1)
    by_cases hd : r.den = 1
    · have he' : (r : ℝ) = r.num.natAbs := by simpa [hd] using he
      rw [he'] at hlo ⊢
      apply exp_profile_algebraic_integer m r.num.natAbs hm
      · exact_mod_cast (show (1 : ℝ) < r.num.natAbs from hlo)
      · have h : (2 : ℝ) * r.num.natAbs ≤ m := by rw [he'] at hr; linarith [hr.2]
        exact_mod_cast h
    · rw [he]
      apply exp_profile_algebraic_noninteger m r.num.natAbs r.den hm
        (by have := r.den_pos; omega) r.reduced
      · rwa [← he]
      · exact noninteger_fundamental_lt_Mrun m r.num.natAbs r.den hm
          (by have := r.den_pos; omega) r.reduced (by rw [← he]; exact hr.2)

/-- Positive rational multiples of an exponent preserve exponential algebraicity. -/
theorem exp_algebraic_rat_mul {x : ℝ} (hx : IsAlgebraic ℚ (Real.exp x))
    (r : ℚ) (hr : 0 ≤ (r : ℝ)) :
    IsAlgebraic ℚ (Real.exp ((r : ℝ) * x)) := by
  apply IsAlgebraic.of_pow r.den_pos
  have he : (r.den : ℝ) * ((r : ℝ) * x) = (r.num.natAbs : ℝ) * x := by
    rw [rat_nonneg_fraction r hr]
    have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    field_simp
  rw [← Real.exp_natCast_mul, he, Real.exp_natCast_mul]
  exact hx.pow _

end KroneckerAlgebraic
