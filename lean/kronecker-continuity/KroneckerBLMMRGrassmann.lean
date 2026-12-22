import KroneckerBLMMROneSink
import KroneckerBLMMROneSource
import KingWalterGrassmannEuler

/-!
# The primitive Euler comparison with one dimension equal to one

The chart calculation of the ordinary Euler characteristic is independent
of the counting series. Its moduli coordinates list the source first.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive
open KroneckerScopedModuli KroneckerAllMPublishedDatum

theorem primitive_one_left (G : Geometry) {m n : ℕ} (hm : 3 ≤ m) (hn : 0 < n) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m 1 n) =
      (m : ℚ) * (G.euler (datum m 1 n) : ℚ) := by
  rw [coefficient_one_sink hm hn, KingWalterExperiment.euler_one_b G m n]
  simp

theorem primitive_one_right (G : Geometry) {m n : ℕ} (hm : 3 ≤ m) (hn : 0 < n) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m n 1) =
      (m : ℚ) * (G.euler (datum m n 1) : ℚ) := by
  have he : G.euler (datum m n 1) = G.euler (datum m 1 n) := by
    rw [← G.euler_comparison, ← G.euler_comparison]
    exact KroneckerExchangeEuler.euler_eq m n 1 _ _
  rw [coefficient_one_source hm hn, he, KingWalterExperiment.euler_one_b G m n]
  simp

end BLMMRPrimitive
end
