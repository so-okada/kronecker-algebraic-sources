import KroneckerBLMMRFlagSplitLattice
import KroneckerBLMMRFlagSplitRanks

/-!
# Endpoints and labels of the two intervals

Only the second summand contributes to jumps below the wall subobject.
Above it, removing the labels of that summand recovers exactly the jumps
of the quotient.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Adapted

variable {R S T : Finset Label} {U : Spaces R} (d : Adapted R S T U)

theorem lower_bot : d.lower ⊥ = ⊥ :=
  congrArg (fun x : Set.Iic U => x.val) d.lowerEquiv.map_bot

theorem lower_top : d.lower ⊤ = U :=
  congrArg (fun x : Set.Iic U => x.val) d.lowerEquiv.map_top

theorem upper_bot : d.upper ⊥ = U :=
  congrArg (fun x : Set.Ici U => x.val) d.upperEquiv.map_bot

theorem upper_top : d.upper ⊤ = ⊤ :=
  congrArg (fun x : Set.Ici U => x.val) d.upperEquiv.map_top

theorem lower_proper (V : Spaces T) :
    d.lower V ≠ ⊥ ∧ d.lower V < U ↔ V ≠ ⊥ ∧ V ≠ ⊤ := by
  constructor
  · rintro ⟨hn,hp⟩
    exact ⟨fun he => hn (he ▸ d.lower_bot), fun he => hp.ne (he ▸ d.lower_top)⟩
  · rintro ⟨hn,hp⟩
    refine ⟨fun he => hn (d.lowerEquiv.injective (Subtype.ext (he.trans d.lower_bot.symm))),
      lt_of_le_of_ne (d.lowerEquiv V).property ?_⟩
    exact fun he => hp (d.lowerEquiv.injective (Subtype.ext (he.trans d.lower_top.symm)))

theorem upper_proper (V : Spaces S) :
    U < d.upper V ∧ d.upper V ≠ ⊤ ↔ V ≠ ⊥ ∧ V ≠ ⊤ := by
  constructor
  · rintro ⟨hn,hp⟩
    exact ⟨fun he => hn.ne' (he ▸ d.upper_bot), fun he => hp (he ▸ d.upper_top)⟩
  · rintro ⟨hn,hp⟩
    refine ⟨lt_of_le_of_ne (d.upperEquiv V).property ?_,
      fun he => hp (d.upperEquiv.injective (Subtype.ext (he.trans d.upper_top.symm)))⟩
    exact fun he => hn (d.upperEquiv.injective (Subtype.ext (he.symm.trans d.upper_bot.symm)))

theorem quotient_jumps (hd : Disjoint S T) (he : S ∪ T = R) (hj : jumps U = T)
    (V : Spaces S) : jumps (d.upper V) \ jumps U = jumps V := by
  rw [d.jumps_upper hd he V,hj]
  ext i
  rw [Finset.mem_sdiff, Finset.mem_union]
  exact ⟨fun h => h.1.resolve_right h.2,
    fun hi => ⟨Or.inl hi,Finset.disjoint_left.mp hd (jumps_subset V hi)⟩⟩

end BLMMRPrimitive.Flags.Adapted
end
