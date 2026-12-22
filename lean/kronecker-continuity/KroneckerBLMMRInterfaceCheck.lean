import KroneckerBLMMR410
import KroneckerBLMMRWallIdentification

/-! The explicit Bézout frame and the frame-independent witness give the
same counting series for m ≥ 3 and positive coprime dimensions. -/
set_option autoImplicit false
noncomputable section
namespace BLMMR410.Canonical
open KroneckerFiniteEnumerationSourceSplit KroneckerSourcePartitionSums
open KroneckerSourceMaximalPath

theorem count_eq (a b x y : ℕ) (shape : ℕ → Bool) (ha : 0 < a) (hb : 0 < b)
    (hx : a ≤ x) (hy : b ≤ y) (hm : Maximal x y shape)
    (hd : (a : ℤ) * y - (b : ℤ) * x = -(Nat.gcd a b : ℕ))
    (P : Nat.Partition a × Nat.Partition b) :
    count a b P = coefficient (x + y) a b shape P := by
  rw [← lambda_unique BLMMR410.witness ha hb]
  exact BLMMR410.witness.count a b x y shape ha hb hx hy hm hd P

/-- This witness uses the explicit dimensions in CanonicalFrame at all
positive pairs. Its construction invokes no geometric identification. -/
def explicitWitness : BLMMRTheorem410 where
  lambda := count
  count := count_eq
  wall := series
  constant := series_constant
  expansion := fun m a b k _ _ _ _ hk => series_coeff m a b k hk

theorem geometric_input_iff :
    BLMMRTheorem32 BLMMR410.witness ↔ BLMMRTheorem32 explicitWitness :=
  geometric_iff _ _

end BLMMR410.Canonical
