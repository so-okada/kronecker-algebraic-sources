import KroneckerBLMMRFlagLines

/-!
# Compactness of the canonical line space

The Kronecker datum with dimension vector (1, 1) is acyclic,
balanced and indivisible for every arrow count, including zero.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerAllMPublishedDatum

theorem lines_compact (n : ℕ) : CompactSpace (lines n) :=
  KingWalterExperiment.canonical_compact (datum n 1 1)
    (acyclic n 1 1) (balanced n 1 1) (indivisible n 1 1 (by decide))

end BLMMRPrimitive.Flags
