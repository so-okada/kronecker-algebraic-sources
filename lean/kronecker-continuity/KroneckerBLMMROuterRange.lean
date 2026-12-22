import KroneckerBLMMRBoundary
import KroneckerBLMMROutside
import KroneckerBLMMROutsideSink

/-!
# Empty moduli spaces beyond the source bound

The shadow bound kills the primitive coefficient. On the geometric side
stability forces injectivity of the combined outgoing arrow map.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive
open KroneckerScopedModuli KroneckerAllMPublishedDatum
open KroneckerCanonicalKroneckerModuli KroneckerReflectionPairModel

theorem empty_outside {m a b : ℕ} (hb : 0 < b) (hout : m*b < a) :
    IsEmpty (space m a b) := by
  constructor
  intro x
  obtain ⟨R,hR⟩ := (space_nonempty_iff m a b).mp ⟨x⟩
  have hs : PairStable (fromRepresentation R) :=
    (KroneckerReflectionPairStability.stable_iff (fromRepresentation R)).mp hR
  exact not_le_of_gt hout
    (KroneckerReflectionKernelDimension.source_bound (fromRepresentation R) hb hs)

theorem primitive_outside (G : Geometry) {m a b : ℕ} (hm : 3 ≤ m) (ha : 0 < a)
    (hb : 0 < b) (hc : a.Coprime b) (hout : m*b < a) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) =
      (m : ℚ) * (G.euler (datum m a b) : ℚ) := by
  have he : G.euler (datum m a b) = 0 := by
    rw [← G.euler_comparison]
    let := empty_outside hb hout
    exact Flags.euler_empty (space m a b) _
  rw [he, coefficient_outside hm ha hb hc hout, Int.cast_zero, mul_zero]

theorem empty_outside_sink {m a b : ℕ} (ha : 0 < a) (hout : m*a < b) :
    IsEmpty (space m a b) := by
  constructor
  intro x
  obtain ⟨R,hR⟩ := (space_nonempty_iff m a b).mp ⟨x⟩
  have hs : PairStable (fromRepresentation R) :=
    (KroneckerReflectionPairStability.stable_iff (fromRepresentation R)).mp hR
  exact not_le_of_gt hout
    (KroneckerReflectionKernelDimension.sink_bound (fromRepresentation R) ha hs)

theorem primitive_outside_sink (G : Geometry) {m a b : ℕ} (hm : 3 ≤ m) (ha : 0 < a)
    (hb : 0 < b) (hc : a.Coprime b) (hout : m*a < b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) =
      (m : ℚ) * (G.euler (datum m a b) : ℚ) := by
  have he : G.euler (datum m a b) = 0 := by
    rw [← G.euler_comparison]
    let := empty_outside_sink ha hout
    exact Flags.euler_empty (space m a b) _
  rw [he, coefficient_outside_sink hm ha hb hc hout, Int.cast_zero, mul_zero]

end BLMMRPrimitive
end
