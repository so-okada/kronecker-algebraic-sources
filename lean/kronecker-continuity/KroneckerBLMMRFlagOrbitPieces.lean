import KroneckerBLMMRFlagOrbitMap
import KroneckerBLMMRQuotientInclusion
import KroneckerBLMMREulerGeometry

/-!
# Open and closed pieces of a filtered quotient

On a saturated locus the topology on equivalence classes restricts
correctly to relatively open and relatively closed pieces. In particular
the outside chart in a tube can be the image of the common open locus.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Topology
open scoped ContinuousMap

variable {m : ℕ} {R : Finset Label} {D X Y : Set (Blocks m R R)}

theorem open_orbitInclusion (h : D ⊆ X) (hs : Saturated D)
    (ho : IsOpen ((Subtype.val : X → Blocks m R R) ⁻¹' D)) :
    IsOpenEmbedding (orbitInclusion h) := by
  refine quotient_open_inclusion (Set.inclusion h) (orbitInclusion h)
    (Quotient.mk (orbitRel D)) (Quotient.mk (orbitRel X))
    isQuotientMap_quotient_mk' isQuotientMap_quotient_mk'
    (continuous_orbitInclusion h) (orbitInclusion_injective h) rfl ?_
    (IsOpenEmbedding.inclusion h ho)
  exact (Set.range_inclusion h).trans (preimage_range_orbitInclusion h hs).symm

theorem closed_orbitInclusion (h : D ⊆ X) (hs : Saturated D)
    (ho : IsClosed ((Subtype.val : X → Blocks m R R) ⁻¹' D)) :
    IsClosedEmbedding (orbitInclusion h) := by
  refine quotient_closed_inclusion (Set.inclusion h) (orbitInclusion h)
    (Quotient.mk (orbitRel D)) (Quotient.mk (orbitRel X))
    isQuotientMap_quotient_mk' isQuotientMap_quotient_mk'
    (continuous_orbitInclusion h) (orbitInclusion_injective h) rfl ?_
    (IsClosedEmbedding.inclusion h ho)
  exact (Set.range_inclusion h).trans (preimage_range_orbitInclusion h hs).symm

theorem Saturated.inter (hx : Saturated X) (hy : Saturated Y) : Saturated (X ∩ Y) := by
  intro A B f h
  exact ⟨hx f h.1,hy f h.2⟩

theorem Saturated.sdiff (hx : Saturated X) (hy : Saturated Y) : Saturated (X \ Y) := by
  intro A B f h
  exact ⟨hx f h.1,fun h' => h.2 (hy f.symm h')⟩

theorem orbit_range_compl (hd : D ⊆ X) (hs : Saturated D) (hx : Saturated X) :
    Set.range (orbitInclusion ((fun _ hz => hz.1) : X \ D ⊆ X)) =
      (Set.range (orbitInclusion hd))ᶜ := by
  have hq : Function.Surjective (Quotient.mk (orbitRel X)) := Quotient.mk_surjective
  apply Set.preimage_injective.mpr hq
  have hl := preimage_range_orbitInclusion ((fun _ hz => hz.1) : X \ D ⊆ X) (hx.sdiff hs)
  have hr := preimage_range_orbitInclusion hd hs
  have he : ((Subtype.val : X → Blocks m R R) ⁻¹' (X \ D)) =
      ((Subtype.val : X → Blocks m R R) ⁻¹' D)ᶜ := by
    ext z
    exact and_iff_right z.property
  exact (hl.trans he).trans (congrArg (fun P : Set X => Pᶜ) hr.symm)

/-- The relative open complement has its own orbit topology. Only
the neighbourhood of the closed piece needs a separate construction. -/
def tube_of_open_orbit (hd : D ⊆ X) (hs : Saturated D) (hx : Saturated X)
    (ho : IsOpen ((Subtype.val : X → Blocks m R R) ⁻¹' D))
    (U : Set (orbit X)) (hu : IsOpen U)
    (hc : Set.range (orbitInclusion ((fun _ hz => hz.1) : X \ D ⊆ X)) ⊆ U)
    (r : U ≃ₕ orbit (X \ D)) (n : ℕ)
    (p : LocalProduct (orbit (X \ D)) (U ∩ Set.range (orbitInclusion hd) : Set (orbit X))
      ({x : Fin n → ℂ | x ≠ 0} : Set (Fin n → ℂ))) :
    ComplexTube (orbit X) (orbit (X \ D)) (orbit D) := by
  have e := open_orbitInclusion hd hs ho
  refine ⟨U,Set.range (orbitInclusion hd),hu,e.isOpen_range,?_,r,
    e.toIsEmbedding.toHomeomorph.symm,n,p⟩
  rw [orbit_range_compl hd hs hx] at hc
  apply Set.eq_univ_of_forall
  intro x
  by_cases h : x ∈ Set.range (orbitInclusion hd)
  · exact Or.inr h
  · exact Or.inl (hc h)

/-- If the opposite stability condition is relatively open then the
extension quotient is closed, and its complement is the common quotient. -/
theorem wall_orbit_pieces (hx : Saturated X) (hy : Saturated Y)
    (ho : IsOpen ((Subtype.val : X → Blocks m R R) ⁻¹' Y)) :
    IsOpenEmbedding (orbitInclusion (Set.inter_subset_left : X ∩ Y ⊆ X)) ∧
    IsClosedEmbedding (orbitInclusion ((fun _ hz => hz.1) : X \ Y ⊆ X)) ∧
    Set.range (orbitInclusion ((fun _ hz => hz.1) : X \ Y ⊆ X)) =
      (Set.range (orbitInclusion (Set.inter_subset_left : X ∩ Y ⊆ X)))ᶜ := by
  have hp : (Subtype.val : X → Blocks m R R) ⁻¹' (X ∩ Y) =
      (Subtype.val : X → Blocks m R R) ⁻¹' Y := by
    ext z
    exact and_iff_right z.property
  have hn : (Subtype.val : X → Blocks m R R) ⁻¹' (X \ Y) =
      ((Subtype.val : X → Blocks m R R) ⁻¹' Y)ᶜ := by
    ext z
    exact and_iff_right z.property
  refine ⟨open_orbitInclusion _ (hx.inter hy) (by rw [hp]; exact ho),
    closed_orbitInclusion _ (hx.sdiff hy) (by rw [hn]; exact ho.isClosed_compl),?_⟩
  have hq : Function.Surjective (Quotient.mk (orbitRel X)) := Quotient.mk_surjective
  apply Set.preimage_injective.mpr hq
  have hl := preimage_range_orbitInclusion ((fun _ hz => hz.1) : X \ Y ⊆ X) (hx.sdiff hy)
  have hr := preimage_range_orbitInclusion (Set.inter_subset_left : X ∩ Y ⊆ X) (hx.inter hy)
  exact (hl.trans hn).trans (congrArg (fun P : Set X => Pᶜ) (hr.trans hp).symm)

end BLMMRPrimitive.Flags
end
