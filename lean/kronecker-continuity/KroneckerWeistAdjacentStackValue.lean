import KroneckerWeistAdjacentBalanceOperator
import KroneckerWeistAdjacentPairMachine

/-! Evaluate the stack by composing the generating series for successive frames. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open KroneckerColoring PowerSeries

variable (m : ℕ) (D : Bal)

def through (u d : ℕ) : Module.End Time Bal :=
  (times (X^u)).comp ((closeDebt m D)^d)

def outer : Frames → Bal →ₗ[Time] Time
  | [] => coeff 0
  | (d,u)::l => (outer l).comp (through m D u (d+1))

def value : Option Position → Time
  | none => 0
  | some (s,l) => outer m D l (X^s)

theorem value_frame (k u s : ℕ) (l : Frames) :
    value m D (some (resumeFrame k u s l)) =
      outer m D l (through m D u k (X^s)) := by
  cases k with
  | zero => simp [resumeFrame, value, through, pow_add]
  | succ k => rfl

theorem palette_sum {A : Type} [AddCommMonoid A] (f : ℕ → A) :
    (∑ i : Palette m, f (grade i)) =
      ∑ j ∈ Finset.range (m+1), m.choose j • f j := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [Palette, grade, Fintype.sum_sigma]

theorem pair_sum (f : ℕ → ℕ → Time) (hz : ∀ k j, f (k+1) (j+1) = 0) :
    (∑ i : Palette m, ∑ j : Palette m, f (grade i) (grade j)) =
      (∑ j ∈ Finset.range (m+1), m.choose j • f 0 j) +
      ∑ k ∈ Finset.range m, m.choose (k+1) • f (k+1) 0 := by
  rw [palette_sum m (fun i => ∑ j : Palette m, f i (grade j)),
    Finset.sum_range_succ', Nat.choose_zero_right, one_smul, palette_sum, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [palette_sum, Finset.sum_range_succ']
  simp [hz]

theorem first_value :
    (∑ i : Palette m, ∑ j : Palette m, value m D (firstPair (grade i) (grade j))) =
      constantCoeff (trees m D) := by
  rw [pair_sum m (fun i j => value m D (firstPair i j)) (by intros; rfl)]
  simp only [firstPair, value_frame]
  simp [outer, through, trees, totals, value]

theorem scale_time (E : Bal →ₗ[Time] Time) (f : Bal) : E (C X*f) = X * E f := by
  rw [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul]

theorem value_rec (hm : 0 < m) (hD : Forest m D) (d u s : ℕ) (l : Frames) :
    value m D (some (s,(d,u)::l)) = X *
      ∑ i : Palette m, ∑ j : Palette m, value m D (nextPair (s,(d,u)::l) (grade i) (grade j)) := by
  let E := (outer m D l).comp (through m D u d)
  have hv : value m D (some (s,(d,u)::l)) = E (closeDebt m D (X^s)) := by
    simp only [value, outer, through, LinearMap.comp_apply, E, pow_succ, mul_apply_eq_comp]
  rw [hv, close_rec m s D hD, single_down m s hm, scale_time,
    pair_sum m (fun i j => value m D (nextPair (s,(d,u)::l) i j)) (by intros; rfl)]
  congr 1
  rw [map_add, map_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [map_nsmul, nextPair]
    split_ifs
    · rw [value_frame]; rfl
    · rw [map_zero]; rfl
  · unfold trees totals
    rw [Finset.mul_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_smul_comm, map_nsmul, map_nsmul, nextPair, value_frame]
    simp only [E, outer, through, LinearMap.comp_apply, times_apply, pow_succ _ d,
      mul_apply_eq_comp, pow_zero]

theorem value_zero (d u s : ℕ) (l : Frames) (hm : 0 < m) (hD : Forest m D) :
    coeff 0 (value m D (some (s,(d,u)::l))) = 0 := by
  rw [value_rec m D hm hD, coeff_zero_X_mul]

end WeistAdjacent
