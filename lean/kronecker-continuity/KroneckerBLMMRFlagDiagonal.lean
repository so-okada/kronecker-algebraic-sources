import KroneckerBLMMRFlagSplitModel

/-!
# Invariant subspaces below and above the distinguished pair

In adapted coordinates the two diagonal blocks act on the subobject
and on the quotient. The off-diagonal block does not enter either test.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Adapted.Triangular

variable {m : ℕ} {R S T : Finset Label} {U : Spaces R} {d : Adapted R S T U}
    {A : Blocks m R R} {B : Blocks m S S} {C : Blocks m T T} {u : Blocks m S T}
    (h : d.Triangular A B C u)

include h

theorem invariant : Invariant A U := by
  intro j x hx
  rw [d.sub, h j x]
  change arrowMap B j (d.e true x).1 = 0
  rw [(d.sub true x).mp hx, map_zero]

theorem lower_invariant (V : Spaces T) : Invariant A (d.lower V) ↔ Invariant C V := by
  constructor
  · intro hi j y hy
    let x := (d.e true).symm (0,y)
    have he : d.e true x = (0,y) := (d.e true).apply_symm_apply _
    have hx : x ∈ d.lower V true := by
      rw [d.mem_lower,he]
      exact ⟨rfl,hy⟩
    have hz := (d.mem_lower V false _).mp (hi j x hx)
    rw [h j x,he] at hz
    simpa only [map_zero,zero_add] using hz.2
  · intro hi j x hx
    obtain ⟨hz,hx'⟩ := (d.mem_lower V true x).mp hx
    rw [d.mem_lower,h j x,hz,map_zero,map_zero,zero_add]
    exact ⟨rfl,hi j _ hx'⟩

theorem upper_invariant (V : Spaces S) : Invariant A (d.upper V) ↔ Invariant B V := by
  constructor
  · intro hi j y hy
    let x := (d.e true).symm (y,0)
    have he : d.e true x = (y,0) := (d.e true).apply_symm_apply _
    have hx : x ∈ d.upper V true := by
      rw [d.mem_upper,he]
      exact hy
    have hz := (d.mem_upper V false _).mp (hi j x hx)
    rw [h j x,he] at hz
    exact hz
  · intro hi j x hx
    rw [d.mem_upper,h j x]
    exact hi j _ ((d.mem_upper V true x).mp hx)

end BLMMRPrimitive.Flags.Adapted.Triangular
end
