import KroneckerBLMMRFlagGraphLift
import KroneckerBLMMRFlagShear

/-!
# The splitting criterion in adapted coordinates

For the graph of f the arrow relation reads u + C f = f B.
Thus the change of splitting with entries representing f has
coboundary −u. This sign comes from taking the quotient first.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {R S T : Finset Label} {U : Spaces R}
variable {A : Blocks m R R} {B : Blocks m S S} {C : Blocks m T T} {u : Blocks m S T}

private theorem offMap_neg (v : Blocks m S T) (j : Fin m) (x : Fibre S true) :
    offMap (-v) j x = -offMap v j x := by
  funext k
  simp only [offMap_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

namespace Adapted.Triangular
variable {d : Adapted R S T U}

theorem invariant_graph_iff (h : d.Triangular A B C u)
    (f : ∀ t, Fibre S t →ₗ[ℂ] Fibre T t) :
    Invariant A (d.graph f) ↔
      ∀ j x, offMap u j x + arrowMap C j (f true x) = f false (arrowMap B j x) := by
  constructor
  · intro hi j x
    let y := (d.e true).symm (x, f true x)
    have ey : d.e true y = (x, f true x) := (d.e true).apply_symm_apply _
    have hy : y ∈ d.graph f true := (d.mem_graph f true y).mpr (by rw [ey])
    have he := (d.mem_graph f false _).mp (hi j y hy)
    rw [h j y, ey] at he
    exact he
  · intro hf j y hy
    apply (d.mem_graph f false _).mpr
    rw [h j y, (d.mem_graph f true y).mp hy]
    exact hf j (d.e true y).1

theorem invariant_graph_change (h : d.Triangular A B C u) (z : Changes S T) :
    Invariant A (d.graph (filterMap z)) ↔ -coboundary B C z = u := by
  rw [h.invariant_graph_iff]
  constructor
  · intro hi
    apply offMap_ext
    intro j x
    rw [offMap_neg, offMap_coboundary, neg_sub, sub_eq_iff_eq_add]
    exact (hi j x).symm
  · intro he j x
    rw [← he, offMap_neg, offMap_coboundary, neg_sub, sub_add_cancel]

/-- A filtered splitting exists exactly when the off-diagonal block
represents zero in the quotient by changes of splitting. -/
theorem split_iff_zero (h : d.Triangular A B C u) :
    (∃ V : Spaces R, Invariant A V ∧ FilteredComplement U V) ↔
      extensionClass B C u = 0 := by
  rw [extension_zero]
  constructor
  · rintro ⟨V,hi,hc⟩
    obtain ⟨f,hf,he⟩ := d.exists_graph hc
    obtain ⟨z,hz⟩ := exists_change f hf
    refine ⟨-z, ?_⟩
    rw [map_neg, ← h.invariant_graph_change, funext hz, ← he]
    exact hi
  · rintro ⟨z,hz⟩
    refine ⟨d.graph (filterMap (-z)), (h.invariant_graph_change (-z)).mpr ?_,
      d.graph_complement (filterMap (-z)) (filterMap_step (-z))⟩
    rw [map_neg, neg_neg, hz]

end Adapted.Triangular
end BLMMRPrimitive.Flags
