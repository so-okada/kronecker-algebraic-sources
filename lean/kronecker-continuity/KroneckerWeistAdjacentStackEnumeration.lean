import KroneckerWeistAdjacentStackValue
import KroneckerWeistAdjacentPairCount

/-! Coefficient-by-coefficient verification for every finite alternating word. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open KroneckerColoring PowerSeries

variable (m : ℕ) (D : Bal) (hm : 0 < m) (hD : Forest m D)
include hm hD

theorem ways_value (n : ℕ) (p : Option Position) :
    ways m n p = coeff n (value m D p) := by
  induction n generalizing p with
  | zero =>
    rcases p with _ | ⟨s, _ | ⟨⟨d,u⟩,l⟩⟩
    · simp [ways_none, value]
    · rw [ways_nil]
      cases s <;> simp [mark, won, value, outer, coeff_X_pow]
    · rw [ways_nil, value_zero m D d u s l hm hD]
      simp [mark, won]
  | succ n ih =>
    rcases p with _ | ⟨s, _ | ⟨⟨d,u⟩,l⟩⟩
    · simp [ways_none, value]
    · rw [ways_succ]
      cases s <;> simp [nextPair, ways_none, value, outer, coeff_X_pow, coeff_one]
    · rw [ways_succ, value_rec m D hm hD, coeff_succ_X_mul]
      simp only [ih, map_sum]

theorem stack_count (n : ℕ) : (count m (n+1) : ℝ) = coeff (n+1) (coeff 1 D) := by
  rw [count_succ, forest_linear m D hD, coeff_succ_X_mul, ← first_value]
  simp only [ways_value m D hm hD, map_sum]

end WeistAdjacent
