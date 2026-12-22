import KroneckerBLMMRTowerModel
import KroneckerStablePairReflection

/-!
# The orbit relation at the zero cut

There are no flag conditions at cut zero. The two changes of basis
therefore give exactly an isomorphism of the central arrow families.
The coordinate identifications on the two arms transport this to
the gauge relation on canonical matrix families.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower
open KroneckerAbstractPairIso (Iso)
open KroneckerCanonicalKroneckerModuli (source target dimension)

variable {m : ℕ} {R : Finset Label}

private def centralCoordinates (A : Blocks m R R) : Iso (arrowMap A) (centralPair A) :=
  ⟨centralEquiv R true, centralEquiv R false, fun j x => (centralPair_apply A j x).symm⟩

theorem central_iso_iff (A B : Rep m R) :
    Nonempty (Iso (centralPair A.val) (centralPair B.val)) ↔ Related 0 A B := by
  constructor
  · rintro ⟨u⟩
    let e := KroneckerAbstractPairIso.trans (centralCoordinates A.val)
      (KroneckerAbstractPairIso.trans u (KroneckerAbstractPairIso.symm (centralCoordinates B.val)))
    let g : Gauge R := fun
      | true => e.source
      | false => e.sink
    refine ⟨g, ?_, e.commutes⟩
    intro t k hk
    exact (Nat.not_lt_zero k hk).elim
  · rintro ⟨g, _, hg⟩
    let e : Iso (arrowMap A.val) (arrowMap B.val) := ⟨g true, g false, hg⟩
    exact ⟨KroneckerAbstractPairIso.trans (KroneckerAbstractPairIso.symm (centralCoordinates A.val))
      (KroneckerAbstractPairIso.trans e (centralCoordinates B.val))⟩

theorem gauge_iff (A B : Rep m R) :
    (∃ g : KroneckerRingQuiverFamilies.Gauge (dimension (size true R) (size false R)) ℂ,
      KroneckerRingQuiverFamilies.gauge (source m) (target m) (dimension (size true R) (size false R))
        g (KroneckerPairGaugeIsoDictionary.family m (size true R) (size false R) (centralPair A.val)) =
          KroneckerPairGaugeIsoDictionary.family m (size true R) (size false R) (centralPair B.val)) ↔
      Related 0 A B :=
  (KroneckerPairGaugeIsoDictionary.gauge_iff m (size true R) (size false R)
    (centralPair A.val) (centralPair B.val)).trans (central_iso_iff A B)

end BLMMRPrimitive.Flags.Tower
end
