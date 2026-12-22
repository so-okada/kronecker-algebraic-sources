import KroneckerAlgebraic.Separation

set_option autoImplicit false

/-! Separation in §7 uses 1 and 3/2 here for all m ≥ 3. Lemma 7.3 uses a different pair. -/
namespace KroneckerAlgebraic

theorem six_mul_sub_one_not_square (d : ℕ) (hd : 0 < d) :
    ¬ IsSquare (6 * d - 1) := by
  rintro ⟨b, hb⟩
  have hmod : (b * b) % 3 = 2 := by omega
  have hcases : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases hcases with h | h | h <;> simp [Nat.mul_mod, h] at hmod

theorem ratio_coprime (d : ℕ) (hd : 0 < d) :
    Nat.Coprime (6 * d - 1) (4 * d) := by
  have hbig : Nat.Coprime (6 * d - 1) (6 * d) :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ 6 * d)).2 (by simp)
  have htwo : Nat.Coprime (6 * d - 1) 2 := by
    apply Nat.coprime_two_right.mpr
    exact ⟨3 * d - 1, by omega⟩
  have hfour : Nat.Coprime (6 * d - 1) 4 := by
    simpa using htwo.pow_right 2
  exact hfour.mul_right (hbig.of_dvd_right (dvd_mul_left d 6))

/-- Nonsquare quotient for d = m − 2 and slopes 1 and 3/2, including Lemma 7.2 at d = 1. -/
theorem slope_ratio_not_square (d : ℕ) (hd : 0 < d) :
    ¬ IsSquare (((6 * d - 1 : ℕ) : ℚ) / (4 * d : ℕ)) := by
  intro h
  have hn := (Rat.isSquare_iff.mp h).1
  have hcop : Nat.Coprime (Int.natAbs (6 * d - 1 : ℕ))
      (Int.natAbs ((4 * d : ℕ) : ℤ)) := by
    simpa [Int.natAbs_mul] using ratio_coprime d hd
  have hnum := Rat.num_div_eq_of_coprime
    (by exact_mod_cast (show 0 < 4 * d by omega)) hcop
  simp only [Int.cast_natCast] at hnum
  rw [hnum, Int.isSquare_natCast_iff] at hn
  exact six_mul_sub_one_not_square d hd hn

/-- Uniform choice for the separation argument of Lemmas 7.2–7.3.
At m ≥ 4 the manuscript chooses a second slope from {2, 3}. -/
theorem uniform_exponent_irrational (m : ℕ) (hm : 3 ≤ m) :
    Irrational (Real.sqrt (discriminant m (3 / 2) / discriminant m 1)) := by
  let d := m - 2
  have hd : 0 < d := by dsimp [d]; omega
  have he : discriminant m (3 / 2) / discriminant m 1 =
      (((6 * d - 1 : ℕ) : ℚ) / ((4 * d : ℕ) : ℚ) : ℚ) := by
    have hmd : (m : ℝ) = (d : ℝ) + 2 := by
      exact_mod_cast (show m = d + 2 by dsimp [d]; omega)
    have h6 : 1 ≤ 6 * d := by omega
    push_cast
    rw [Nat.cast_sub h6]
    push_cast
    rw [hmd]
    dsimp [discriminant]
    ring_nf
  rw [he]
  apply (irrational_sqrt_ratCast_iff_of_nonneg (by positivity)).mpr
  exact slope_ratio_not_square d hd

theorem uniform_separation (m : ℕ) (hm : 3 ≤ m) (F : ℝ → ℝ)
    (gs : GelfondSchneider) (hF : 0 < F 1)
    (h1 : IsAlgebraic ℚ (Real.exp (F 1)))
    (h32 : IsAlgebraic ℚ (Real.exp (F (3 / 2)))) :
    normalized m F 1 ≠ normalized m F (3 / 2) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : 0 < discriminant m 1 := by dsimp [discriminant]; nlinarith
  have ht : 0 < discriminant m (3 / 2) := by dsimp [discriminant]; nlinarith
  apply normalized_ne_of_algebraic gs hs ht hF h1 h32
  · apply algebraic_sqrt (le_of_lt (div_pos ht hs))
    have hreal : IsAlgebraic ℚ (algebraMap ℚ ℝ
        (((m : ℚ) * (3 / 2) - 1 - (3 / 2) ^ 2) / ((m : ℚ) - 2))) :=
      isAlgebraic_algebraMap _
    convert hreal using 1; simp [discriminant]; ring
  · exact uniform_exponent_irrational m hm

end KroneckerAlgebraic
