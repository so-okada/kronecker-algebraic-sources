import KroneckerBLMMRPrimitive
import KroneckerFiniteQuiverStableIso

/-!
# Uniqueness at dimension (1,m)

The self Euler form is one. The positive Euler form criterion therefore
puts all stable matrix families in a single orbit, if any exist.
-/

set_option autoImplicit false
namespace BLMMRPrimitive
open KroneckerCanonicalKroneckerModuli

theorem axis_subsingleton (m : ℕ) : Subsingleton (space m 1 m) := by
  refine KroneckerStableOrbitEuler.stableOrbit_subsingleton
    (source m) (target m) (dimension 1 m) (character 1 m) ?_
  simp [source, target, dimension, Fin.sum_univ_two]

end BLMMRPrimitive
