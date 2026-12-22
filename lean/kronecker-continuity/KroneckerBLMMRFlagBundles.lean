import KroneckerBLMMRFlagOrbits
import KroneckerBLMMRFlagEvaluation
import KroneckerBLMMRFlagCrossing
import KroneckerBLMMRFlagExact
import KroneckerBLMMRFlagBetti
import KroneckerBLMMRFlagProjective

/-!
# From relative homology and projective bundle formulas to a wall jump

All spaces below are quotients of actual subsets of complex matrix space.
For the two changed loci we use the quotients of the set differences.
The comparison of these spaces with projectivized extension bundles
and the existence of the exact sequences are geometric obligations.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module KroneckerOrdinarySingularEuler

variable {m : ℕ} {L S T : Finset Label} {w : Label → ℚ} {c : ℚ}

def baseSpace (U : Set (Blocks m S S)) (V : Set (Blocks m T T)) : TopCat.{0} :=
  TopCat.of (orbit U × orbit V)

/-- X is the plus side and Y the minus side. U and V are the two
stable factor loci at the wall. -/
structure WallHomology (U : Set (Blocks m S S)) (V : Set (Blocks m T T))
    (X Y : Set (Blocks m (S ∪ T) (S ∪ T))) : Prop where
  plus : Admissible (orbit X)
  minus : Admissible (orbit Y)
  gained : Admissible (orbit (X \ Y))
  lost : Admissible (orbit (Y \ X))
  relative : CommonExact (orbit X) (orbit Y) (orbit (X \ Y)) (orbit (Y \ X))
  bundles :
    ((U = ∅ ∨ V = ∅) ∧ X \ Y = ∅ ∧ Y \ X = ∅) ∨
    (∃ A ∈ U, ∃ C ∈ V, Admissible (orbit U) ∧ Admissible (orbit V) ∧
      Admissible (baseSpace U V) ∧ KunnethRanks (orbit U) (orbit V) (baseSpace U V) ∧
      ProjectiveRanks (finrank ℂ (ExtensionSpace A C)) (baseSpace U V) (orbit (X \ Y)) ∧
      ProjectiveRanks (finrank ℂ (ExtensionSpace C A)) (baseSpace U V) (orbit (Y \ X)))

theorem WallHomology.cancel {U : Set (Blocks m S S)} {V : Set (Blocks m T T)}
    {X Y : Set (Blocks m (S ∪ T) (S ∪ T))} (h : WallHomology U V X Y) :
    orbitEuler X - orbitEuler (X \ Y) = orbitEuler Y - orbitEuler (Y \ X) := by
  rw [orbitEuler_of_admissible h.plus, orbitEuler_of_admissible h.gained,
    orbitEuler_of_admissible h.minus, orbitEuler_of_admissible h.lost]
  exact euler_relative h.plus h.minus h.gained h.lost
    (common_ranks_of_exact h.plus h.minus h.gained h.lost h.relative)

theorem WallHomology.local_loci (hw : Decreasing L w) (tie : Tied L w c S T)
    {X Y : Set (Blocks m (S ∪ T) (S ∪ T))}
    (h : WallHomology (locus m w c S) (locus m w c T) X Y) :
    LocalLoci m S T (orbitEuler Y) (orbitEuler X)
      (orbitEuler (locus m w c S)) (orbitEuler (locus m w c T)) := by
  have e := h.cancel
  rcases h.bundles with ⟨hz,hX,hY⟩ | ⟨A,hA,C,hC,hu,hv,hb,hp,hg,hl⟩
  · left
    rw [hX, hY, orbitEuler_empty, sub_zero, sub_zero] at e
    refine ⟨?_,e⟩
    rcases hz with hz | hz
    · rw [hz, orbitEuler_empty, zero_mul]
    · rw [hz, orbitEuler_empty, mul_zero]
  · right
    obtain ⟨θ,hθ⟩ := common_parameter (m := m) hw c (slope w c S)
    refine ⟨θ,A,C,orbitEuler X - orbitEuler (X \ Y),
      (hθ S tie.1 rfl A).mpr hA, (hθ T tie.2.1 tie.2.2.2.symm C).mpr hC,?_,?_⟩
    · rw [orbitEuler_of_admissible h.gained, euler_projective hb h.gained hg,
        euler_product hu hv hb hp, orbitEuler_of_admissible hu, orbitEuler_of_admissible hv]
      ring
    · rw [e, orbitEuler_of_admissible h.lost, euler_projective hb h.lost hl,
        euler_product hu hv hb hp, orbitEuler_of_admissible hu, orbitEuler_of_admissible hv]
      ring

end BLMMRPrimitive.Flags
end
