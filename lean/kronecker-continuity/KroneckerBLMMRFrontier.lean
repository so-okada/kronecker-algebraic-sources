import KroneckerBLMMRFundamental
import KroneckerBLMMRRealRoots
import KroneckerBLMMRFirstCore

/-!
# The first dimension beyond the unconditional norm range

At the first possible norm of an unresolved pair, one scalar Euler
calculation suffices. The polynomial in this statement is obtained
from the array, independently of the moduli problem.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive
open KroneckerScopedModuli KroneckerAllMPublishedDatum

theorem compared_first_iff (G : Geometry) {m : ℕ} (hm : 3 ≤ m) :
    Compared G m 2 3 ↔ (G.euler (datum m 2 3) : ℚ) = firstCore m := by
  unfold Compared
  rw [coefficient_first_core_normalized hm]
  have hn : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  exact ⟨fun h => (mul_left_cancel₀ hn h).symm, fun h => by rw [h]⟩

theorem frontier_iff (G : Geometry) {m : ℕ} (hm : 3 ≤ m) :
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → 13 - 6*(m : ℤ) ≤ normValue m a b →
      Compared G m a b) ↔ (G.euler (datum m 2 3) : ℚ) = firstCore m := by
  rw [← compared_first_iff G hm]
  constructor
  · intro h
    apply h 2 3 (by decide) (by decide) (by decide)
    apply le_of_eq
    unfold normValue
    push_cast
    ring
  · intro he a b ha hb hc hq
    exact primitive_of_first_pair G hm ha hb hc hq he

theorem euler_nonnegative_norm (G : Geometry) {m a b : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hq : 0 ≤ normValue m a b) :
    G.euler (datum m a b) = if normValue m a b = 1 then 1 else 0 := by
  have h := primitive_of_norm G hm ha hb hc (by omega)
  rw [coefficient_nonnegative_norm hm ha hb hc hq] at h
  have hn : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have he : (G.euler (datum m a b) : ℚ) = ((if normValue m a b = 1 then 1 else 0 : ℤ) : ℚ) := by
    apply mul_left_cancel₀ hn
    rw [← h]
    split <;> simp
  exact_mod_cast he

end BLMMRPrimitive
end
