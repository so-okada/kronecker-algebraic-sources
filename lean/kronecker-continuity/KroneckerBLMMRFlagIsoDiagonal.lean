import KroneckerBLMMRFlagIsoBlocks
import KroneckerBLMMRFlagOrbits

/-!
# Arrow equations for an isomorphism of filtered extensions

The intertwining equation in adapted coordinates has two diagonal
equations and a third equation for the extension blocks. Evaluate on
the two coordinate summands to separate them.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Adapted

variable {m : ℕ} {R S T : Finset Label} {U V : Spaces R}
  {d : Adapted R S T U} {d' : Adapted R S T V}
  {A A' : Blocks m R R} {B B' : Blocks m S S} {C C' : Blocks m T T} {u v : Blocks m S T}

theorem Triangular.intertwine (h : d.Triangular A B C u) (h' : d'.Triangular A' B' C' v)
    (g : ∀ t, Fibre R t ≃ₗ[ℂ] Fibre R t)
    (hg : ∀ t k x, g t x ∈ stepSpace R t k ↔ x ∈ stepSpace R t k)
    (hs : ∀ t x, g t x ∈ V t ↔ x ∈ U t)
    (ha : ∀ j x, g false (arrowMap A j x) = arrowMap A' j (g true x)) :
    ∃ F : BlockIso S T,
      (∀ j x, F.b false (arrowMap B j x) = arrowMap B' j (F.b true x)) ∧
      (∀ j y, F.c false (arrowMap C j y) = arrowMap C' j (F.c true y)) ∧
      (∀ j x, F.f false (arrowMap B j x) + F.c false (offMap u j x) =
        offMap v j (F.b true x) + arrowMap C' j (F.f true x)) := by
  obtain ⟨F,hF⟩ := d.block_iso d' g hg hs
  have eq (j : Fin m) (x : Fibre S true) (y : Fibre T true) :
      (F.b false (arrowMap B j x),
        F.f false (arrowMap B j x) + F.c false (offMap u j x + arrowMap C j y)) =
      (arrowMap B' j (F.b true x),
        offMap v j (F.b true x) + arrowMap C' j (F.f true x + F.c true y)) := by
    let z := (d.e true).symm (x,y)
    have hz : d.e true z = (x,y) := (d.e true).apply_symm_apply _
    have hh := congrArg (d'.e false) (ha j z)
    rw [hF, h j, h' j, hF, hz] at hh
    exact hh
  refine ⟨F, ?_, ?_, ?_⟩
  · intro j x
    exact congrArg Prod.fst (eq j x 0)
  · intro j y
    simpa only [map_zero, zero_add] using congrArg Prod.snd (eq j 0 y)
  · intro j x
    simpa only [map_zero, add_zero] using congrArg Prod.snd (eq j x 0)

theorem Triangular.diagonal_iso (h : d.Triangular A B C u) (h' : d'.Triangular A' B' C' v)
    (g : ∀ t, Fibre R t ≃ₗ[ℂ] Fibre R t)
    (hg : ∀ t k x, g t x ∈ stepSpace R t k ↔ x ∈ stepSpace R t k)
    (hs : ∀ t x, g t x ∈ V t ↔ x ∈ U t)
    (ha : ∀ j x, g false (arrowMap A j x) = arrowMap A' j (g true x)) :
    FilteredIso B B' ∧ FilteredIso C C' := by
  obtain ⟨F,hb,hc,_⟩ := h.intertwine h' g hg hs ha
  exact ⟨⟨F.b,F.bstep,hb⟩,⟨F.c,F.cstep,hc⟩⟩

end BLMMRPrimitive.Flags.Adapted
end
