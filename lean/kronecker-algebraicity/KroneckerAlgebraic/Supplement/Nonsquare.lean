import KroneckerAlgebraic.CenteredSlopes
import KroneckerEndpointRoots

/-! Lemma 7.3 of `kronecker-algebraic.tex`. A parity split on k = m - 2
gives the prescribed witnesses, using the product test in CenteredSlopes
and the reduced-numerator argument of KroneckerAlgebraic.Nonsquare. -/
set_option autoImplicit false
namespace KroneckerAlgebraic.Supplement
open KroneckerEndpointRoots

/-- Claim 1. All three slopes belong to the open root interval. -/
theorem interior_one_two_three (m : ℕ) (hm : 4 ≤ m) :
    ∀ s ∈ ({1, 2, 3} : Set ℝ), s ∈ Set.Ioo (lowerRoot m) (upperRoot m) := by
  have h : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hl := lowerRoot_lt_one (show (2 : ℝ) < m by linarith)
  have hu := upperRoot_gt_m_sub_one (show (2 : ℝ) < m by linarith)
  intro s hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;> constructor <;> linarith

private theorem nonsquare_mod_four (a : ℕ) (ha : a % 4 = 3) : ¬ IsSquare a := by
  rintro ⟨b, rfl⟩
  rw [Nat.mul_mod] at ha
  have h : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases h with h | h | h | h <;> norm_num [h] at ha

private theorem ratio_two (k : ℕ) (hk : 2 ≤ k) (he : k % 2 = 0) :
    ¬ IsSquare (((2 * k - 1 : ℕ) : ℚ) / k) := by
  intro h
  have hn := (Rat.isSquare_iff.mp h).1
  have hc : Nat.Coprime (2 * k - 1) (2 * k) :=
    (Nat.coprime_self_sub_left (by omega : 1 ≤ 2 * k)).2 (by simp)
  have hcop : Nat.Coprime (Int.natAbs (2 * k - 1 : ℕ)) (Int.natAbs (k : ℤ)) := by
    simpa using hc.of_dvd_right (dvd_mul_left k 2)
  have heq := Rat.num_div_eq_of_coprime (by exact_mod_cast (show 0 < k by omega)) hcop
  simp only [Int.cast_natCast] at heq
  rw [heq, Int.isSquare_natCast_iff] at hn
  have hmod : (2 * k - 1) % 4 = 3 := by
    have hsum : 2*k - 1 + 1 = 2*k := Nat.sub_add_cancel (by omega)
    generalize 2*k - 1 = a at hsum ⊢
    omega
  exact nonsquare_mod_four (2 * k - 1) hmod hn

private theorem ratio_three (k : ℕ) (hk : 2 ≤ k) (ho : k % 2 ≠ 0) :
    ¬ IsSquare (((3 * k - 4 : ℕ) : ℚ) / k) := by
  apply quotient_not_square_of_product _ _ (by omega)
  apply nonsquare_mod_four
  rw [Nat.mul_mod]
  rcases (show k % 4 = 1 ∨ k % 4 = 3 by omega) with h | h
  · rw [h, show (3 * k - 4) % 4 = 3 by omega]
  · rw [h, show (3 * k - 4) % 4 = 1 by omega]

/-- Claim 2. The rational expression is D_m(s)/D_m(1) of equation (1.3).
For even k use the numerator at 2. For odd k use the product at 3. -/
theorem nonsquare_large (m : ℕ) (hm : 4 ≤ m) :
    ∃ s ∈ ({2, 3} : Set ℚ), ¬ IsSquare
      (((m : ℚ) * s - 1 - s ^ 2) / ((m : ℚ) * 1 - 1 - 1 ^ 2)) := by
  let k := m - 2
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hmk : (m : ℚ) = k + 2 := by
    exact_mod_cast (show m = k + 2 by dsimp [k]; omega)
  by_cases he : k % 2 = 0
  · refine ⟨2, by simp, ?_⟩
    have h := ratio_two k hk he
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
    rw [hmk]
    ring_nf at h ⊢
    exact h
  · refine ⟨3, by simp, ?_⟩
    have h := ratio_three k hk he
    rw [Nat.cast_sub (by omega : 4 ≤ 3 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at h
    rw [hmk]
    ring_nf at h ⊢
    exact h

end KroneckerAlgebraic.Supplement
