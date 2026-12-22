import KroneckerBLMMRFlagIsoWall

/-!
# Inclusions of filtered orbit spaces

Both loci use the same filtered isomorphisms. Inclusion therefore
induces a continuous injection. For a saturated locus, membership in
the image is detected on any representative of the larger quotient.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Topology

variable {m : ℕ} {R : Finset Label} {U V : Set (Blocks m R R)}

def Saturated (U : Set (Blocks m R R)) : Prop :=
  ∀ ⦃A B : Blocks m R R⦄, FilteredIso A B → A ∈ U → B ∈ U

theorem saturated_side (m : ℕ) (w : Label → ℚ) (c : ℚ) (R S : Finset Label) :
    Saturated (side m w c R S) := by
  intro A B h
  exact (h.side_iff w c S).mp

theorem saturated_changed (m : ℕ) (w : Label → ℚ) (c : ℚ) (R S T : Finset Label) :
    Saturated (side m w c R S \ side m w c R T) := by
  intro A B h
  exact (h.changed_iff w c S T).mp

def orbitInclusion (h : U ⊆ V) : orbit U → orbit V := by
  change Quotient (orbitRel U) → Quotient (orbitRel V)
  refine Quotient.lift (fun A : U => Quotient.mk (orbitRel V) ⟨A.val, h A.property⟩) ?_
  intro A B hAB
  apply Quotient.sound
  exact hAB

theorem orbitInclusion_mk (h : U ⊆ V) (A : U) :
    orbitInclusion h (Quotient.mk (orbitRel U) A) =
      Quotient.mk (orbitRel V) ⟨A.val, h A.property⟩ := rfl

theorem orbitInclusion_injective (h : U ⊆ V) : Function.Injective (orbitInclusion h) := by
  intro x y
  change Quotient (orbitRel U) at x y
  refine Quotient.inductionOn₂ x y ?_
  intro A B he
  rw [orbitInclusion_mk, orbitInclusion_mk] at he
  have hi := Quotient.exact he
  apply Quotient.sound
  exact hi

theorem continuous_orbitInclusion (h : U ⊆ V) : Continuous (orbitInclusion h) := by
  have hi : Continuous (fun A : U => (⟨A.val, h A.property⟩ : V)) :=
    continuous_subtypeVal.subtype_mk _
  have hq : Continuous (Quotient.mk (orbitRel V)) := continuous_quotient_mk'
  unfold orbitInclusion
  apply Continuous.quotient_lift
  exact hq.comp hi

theorem preimage_range_orbitInclusion (h : U ⊆ V) (hs : Saturated U) :
    (Quotient.mk (orbitRel V)) ⁻¹' Set.range (orbitInclusion h) =
      (Subtype.val : V → Blocks m R R) ⁻¹' U := by
  ext A
  change (∃ x : orbit U, orbitInclusion h x = Quotient.mk (orbitRel V) A) ↔ A.val ∈ U
  constructor
  · rintro ⟨x,hx⟩
    revert hx
    change Quotient (orbitRel U) at x
    refine Quotient.inductionOn x ?_
    intro B hb
    rw [orbitInclusion_mk] at hb
    have hi : FilteredIso B.val A.val := Quotient.exact hb
    exact hs hi B.property
  · intro ha
    exact ⟨Quotient.mk (orbitRel U) ⟨A.val, ha⟩, rfl⟩

theorem isOpen_range_orbitInclusion_iff (h : U ⊆ V) (hs : Saturated U) :
    IsOpen (Set.range (orbitInclusion h)) ↔
      IsOpen ((Subtype.val : V → Blocks m R R) ⁻¹' U) := by
  have hq : Topology.IsQuotientMap (Quotient.mk (orbitRel V)) := isQuotientMap_quotient_mk'
  rw [← preimage_range_orbitInclusion h hs]
  exact hq.isCoinducing.isOpen_preimage.symm

theorem isClosed_range_orbitInclusion_iff (h : U ⊆ V) (hs : Saturated U) :
    IsClosed (Set.range (orbitInclusion h)) ↔
      IsClosed ((Subtype.val : V → Blocks m R R) ⁻¹' U) := by
  have hq : Topology.IsQuotientMap (Quotient.mk (orbitRel V)) := isQuotientMap_quotient_mk'
  rw [← preimage_range_orbitInclusion h hs]
  exact hq.isCoinducing.isClosed_preimage.symm

end BLMMRPrimitive.Flags
end
