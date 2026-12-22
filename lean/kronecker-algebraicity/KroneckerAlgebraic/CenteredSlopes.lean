import KroneckerAlgebraic.Separation

set_option autoImplicit false

/-! Alternative separation argument for §7. The two noninteger slopes m/2-1/3 and m/2-1/6 avoid both the central-value formula and
integer-slope algebraicity in the separation argument. -/
noncomputable section
namespace KroneckerAlgebraic

def leftSlope (m : ℝ) : ℝ := m / 2 - 1 / 3
def rightSlope (m : ℝ) : ℝ := m / 2 - 1 / 6

theorem leftSlope_noninteger (m : ℕ) : ¬ ∃ z : ℤ, leftSlope m = z := by
  rintro ⟨z, hz⟩
  have he : 3 * (m : ℤ) - 2 = 6 * z := by
    exact_mod_cast (show 3 * (m : ℝ) - 2 = 6 * z by dsimp [leftSlope] at hz; linarith)
  omega

theorem rightSlope_noninteger (m : ℕ) : ¬ ∃ z : ℤ, rightSlope m = z := by
  rintro ⟨z, hz⟩
  have he : 3 * (m : ℤ) - 1 = 6 * z := by
    exact_mod_cast (show 3 * (m : ℝ) - 1 = 6 * z by dsimp [rightSlope] at hz; linarith)
  omega

theorem centered_slopes_bounds (m : ℕ) (hm : 3 ≤ m) :
    1 < leftSlope m ∧ leftSlope m < rightSlope m ∧ rightSlope m < (m : ℝ) / 2 := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  dsimp [leftSlope, rightSlope]
  constructor
  · linarith
  · constructor <;> linarith

theorem centered_product_not_square (X : ℕ) (hX : 6 ≤ X) :
    ¬ IsSquare ((X - 4) * (X - 1)) := by
  have h1 : X - 1 + 1 = X := by omega
  have h2 : X - 2 + 2 = X := by omega
  have h3 : X - 3 + 3 = X := by omega
  have h4 : X - 4 + 4 = X := by omega
  have hlo : (X - 3) ^ 2 < (X - 4) * (X - 1) := by nlinarith
  have hhi : (X - 4) * (X - 1) < (X - 2) ^ 2 := by nlinarith
  rintro ⟨b, hb⟩
  have hbl : X - 3 < b := by nlinarith [sq_nonneg ((X - 3 : ℕ) : ℤ)]
  have hbu : b < X - 2 := by nlinarith
  omega

theorem quotient_not_square_of_product (a b : ℕ) (hb : 0 < b)
    (hn : ¬ IsSquare (a * b)) : ¬ IsSquare ((a : ℚ) / b) := by
  intro h
  have hs := h.mul (show IsSquare ((b : ℚ) * b) from ⟨b, rfl⟩)
  have he : ((a : ℚ) / b) * ((b : ℚ) * b) = ((a * b : ℕ) : ℚ) := by
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    push_cast
    field_simp
  rw [he, Rat.isSquare_natCast_iff] at hs
  exact hn hs

theorem centered_ratio_not_square (X : ℕ) (hX : 6 ≤ X) :
    ¬ IsSquare (((X - 1 : ℕ) : ℚ) / ((X - 4 : ℕ) : ℚ)) :=
  quotient_not_square_of_product _ _ (by omega)
    (by simpa [Nat.mul_comm] using centered_product_not_square X hX)

theorem centered_discriminants (m : ℝ) :
    discriminant m (leftSlope m) = (9 * (m ^ 2 - 4) - 4) / 36 ∧
    discriminant m (rightSlope m) = (9 * (m ^ 2 - 4) - 1) / 36 := by
  dsimp [discriminant, leftSlope, rightSlope]
  constructor <;> ring

theorem centered_exponent_irrational (m : ℕ) (hm : 3 ≤ m) :
    Irrational (Real.sqrt (discriminant m (rightSlope m) /
      discriminant m (leftSlope m))) := by
  let X := 9 * (m ^ 2 - 4)
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have hX : 45 ≤ X := by dsimp [X]; nlinarith [Nat.sub_add_cancel hm2]
  have he : (X : ℝ) = 9 * ((m : ℝ) ^ 2 - 4) := by
    dsimp [X]
    rw [Nat.cast_mul, Nat.cast_sub hm2]
    push_cast
    rfl
  have hrat : discriminant m (rightSlope m) / discriminant m (leftSlope m) =
      ((((X - 1 : ℕ) : ℚ) / ((X - 4 : ℕ) : ℚ) : ℚ) : ℝ) := by
    rw [(centered_discriminants m).1, (centered_discriminants m).2,
      div_div_div_cancel_right₀ (by norm_num : (36 : ℝ) ≠ 0), ← he]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_sub (by omega : 4 ≤ X)]
    norm_num
  rw [hrat]
  exact (irrational_sqrt_ratCast_iff_of_nonneg (by positivity)).mpr
    (centered_ratio_not_square X (by omega))

theorem centered_separation (m : ℕ) (hm : 3 ≤ m) (F : ℝ → ℝ)
    (gs : GelfondSchneider) (hF : 0 < F (leftSlope m))
    (hleft : IsAlgebraic ℚ (Real.exp (F (leftSlope m))))
    (hright : IsAlgebraic ℚ (Real.exp (F (rightSlope m)))) :
    normalized m F (leftSlope m) ≠ normalized m F (rightSlope m) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hdL : 0 < discriminant m (leftSlope m) := by
    rw [(centered_discriminants m).1]
    nlinarith
  have hdR : 0 < discriminant m (rightSlope m) := by
    rw [(centered_discriminants m).2]
    nlinarith
  apply normalized_ne_of_algebraic gs hdL hdR hF hleft hright
  · apply algebraic_sqrt (le_of_lt (div_pos hdR hdL))
    have hq : IsAlgebraic ℚ (algebraMap ℚ ℝ
        ((9 * ((m : ℚ) ^ 2 - 4) - 1) / (9 * ((m : ℚ) ^ 2 - 4) - 4))) :=
      isAlgebraic_algebraMap _
    rw [(centered_discriminants m).1, (centered_discriminants m).2,
      div_div_div_cancel_right₀ (by norm_num : (36 : ℝ) ≠ 0)]
    convert hq using 1
    simp
  · exact centered_exponent_irrational m hm

end KroneckerAlgebraic
