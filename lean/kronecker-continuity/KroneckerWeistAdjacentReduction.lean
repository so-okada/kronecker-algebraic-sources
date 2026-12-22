import KroneckerWeistAdjacentFrame
import KroneckerWeistAdjacentFussCoefficients
import KroneckerScopedPublishedAdjacent

/-! Deduction of the production equality from the pointed alternating-word identity. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open PowerSeries KroneckerScopedModuli KroneckerAllMPublishedDatum
open KroneckerFiniteCoefficientIntegration

def Pointed (m a : ℕ) : Prop :=
  ∃ F : PowerSeries ℝ, F = 1 + X * F^((m-1)^2) ∧
    ((a : ℝ)+1) * count m (a+1) = (m : ℝ) * coeff a (F^((m-1)*m))

theorem adjacent_of_pointed (G : Geometry) (S : FiniteEnumeration G) (m a : ℕ)
    (hm : 3 ≤ m) (ha : 0 < a) (hp : Pointed m a) :
    (G.euler (datum m a (a+1)) : ℝ) =
      (m : ℝ) / (((a : ℝ)+1)*(((m-1 : ℕ) : ℝ)*a+m)) *
        ((((m-1)^2*a+(m-1)*m).choose a : ℕ) : ℝ) := by
  obtain ⟨F, hF, hc⟩ := hp
  have he : (count m (a+1) : ℝ) = (m : ℝ) * (G.euler (datum m a (a+1)) : ℝ) := by
    exact_mod_cast adjacent_frame G S m a hm ha
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hd : 0 < ((m-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m-1 by omega)
  have hk := fuss_coeff ((m-1)^2) (pow_pos (by omega) _)
    F hF a ((m-1)*m)
  rw [he, mul_left_comm] at hc
  have heq := mul_left_cancel₀ hm'.ne' hc
  rw [← heq, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul] at hk
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  apply mul_left_cancel₀ hd.ne'
  linear_combination hk

theorem formula_of_pointed (G : Geometry) (S : FiniteEnumeration G)
    (h : ∀ m a, 3 ≤ m → 0 < a → Pointed m a) :
    KroneckerScopedPublishedAdjacent.Formula G where
  finite m a hm ha := adjacent_of_pointed G S m a hm ha (h m a hm ha)

end WeistAdjacent
