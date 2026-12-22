import KroneckerBLMMRAxisSpan
import KroneckerBLMMRAxisUnique
import KroneckerBLMMROneSink
import KroneckerBLMMROneSource
import KroneckerBLMMRFlagEmpty

/-!
# An unconditional range of the primitive Euler comparison

For b ≥ m a stable representation of dimension (1,b) must have b = m.
At equality there is one orbit. The proof uses singular homology of
the empty space or the one-point space, and vertex exchange for (b,1).
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive
open KroneckerScopedModuli KroneckerAllMPublishedDatum
open KroneckerOrdinarySingularEuler KroneckerCanonicalKroneckerModuli

theorem boundary_euler (G : Geometry) {m b : ℕ} (hm : 0 < m) (hb : m ≤ b) :
    G.euler (datum m 1 b) = (m.choose b : ℤ) := by
  rw [← G.euler_comparison]
  change ordinaryEuler (space m 1 b) _ = _
  rcases hb.eq_or_lt with he | hl
  · subst b
    let := axis_nonempty m hm
    let := axis_subsingleton m
    rw [Nat.choose_self, Nat.cast_one]
    exact ordinaryEuler_singleton _
  · let := empty_beyond hl
    rw [Nat.choose_eq_zero_of_lt hl, Nat.cast_zero]
    exact Flags.euler_empty _ _

theorem primitive_one_beyond (G : Geometry) {m b : ℕ} (hm : 3 ≤ m) (hb : m ≤ b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m 1 b) =
      (m : ℚ) * (G.euler (datum m 1 b) : ℚ) := by
  rw [coefficient_one_sink hm (by omega : 0 < b), boundary_euler G (by omega) hb]
  simp

theorem primitive_beyond_one (G : Geometry) {m a : ℕ} (hm : 3 ≤ m) (ha : m ≤ a) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a 1) =
      (m : ℚ) * (G.euler (datum m a 1) : ℚ) := by
  have he : G.euler (datum m a 1) = G.euler (datum m 1 a) := by
    rw [← G.euler_comparison, ← G.euler_comparison]
    exact KroneckerExchangeEuler.euler_eq m a 1 _ _
  rw [coefficient_one_source hm (by omega : 0 < a), he, boundary_euler G (by omega) ha]
  simp

end BLMMRPrimitive
end
