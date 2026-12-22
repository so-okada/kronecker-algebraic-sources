import KroneckerBLMMRFlagWallUnique

/-!
# Complementary jumps split the coordinate flags

The dimension formula applies both to the two central spaces and to
their intersections with any flag step. At each step the disjoint
partition of the jump labels gives the required sum of dimensions.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

def FilteredComplement {R : Finset Label} (U V : Spaces R) : Prop :=
  U ⊓ V = ⊥ ∧ U ⊔ V = ⊤ ∧ ∀ t k,
    (U t ⊓ stepSpace R t k) ⊔ (V t ⊓ stepSpace R t k) = stepSpace R t k

private theorem sup_eq_of_rank {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {U V W : Submodule ℂ E} (hi : U ⊓ V = ⊥)
    (hu : U ≤ W) (hv : V ≤ W) (hr : finrank ℂ U + finrank ℂ V = finrank ℂ W) :
    U ⊔ V = W := by
  apply Submodule.eq_of_le_of_finrank_eq (sup_le hu hv)
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, hi] at hr
  simpa using hr

theorem filteredComplement_of_jumps {R : Finset Label} {U V : Spaces R}
    (h : U ⊓ V = ⊥) (hd : Disjoint (jumps U) (jumps V)) (he : jumps U ∪ jumps V = R) :
    FilteredComplement U V := by
  have hi (t : Bool) : U t ⊓ V t = ⊥ := congrFun h t
  refine ⟨h, ?_, ?_⟩
  · funext t
    change U t ⊔ V t = (⊤ : Submodule ℂ (Fibre R t))
    refine sup_eq_of_rank (hi t) le_top le_top ?_
    have hr := size_union hd t
    rw [he, size_jumps, size_jumps] at hr
    have ht := size_jumps (⊤ : Spaces R) t
    rw [jumps_top] at ht
    exact hr.symm.trans ht
  · intro t k
    have hz : (U t ⊓ stepSpace R t k) ⊓ (V t ⊓ stepSpace R t k) = ⊥ :=
      bot_unique ((inf_le_inf inf_le_left inf_le_left).trans (hi t).le)
    refine sup_eq_of_rank hz inf_le_right inf_le_right ?_
    let cut (S : Finset Label) := S.filter (fun i => i.2 ≤ k)
    have rank (W : Spaces R) : size t (cut (jumps W)) =
        finrank ℂ (W t ⊓ stepSpace R t k : Submodule ℂ (Fibre R t)) := by
      have hp : part t (cut (jumps W)) = (part t (jumps W)).filter (fun i => i.2 ≤ k) := by
        ext i
        simp only [part, cut, Finset.mem_filter]
        tauto
      rw [size, hp, part_jumps, jumpSet_step]
    have hd' : Disjoint (cut (jumps U)) (cut (jumps V)) :=
      Finset.disjoint_left.mpr (fun _ hu hv =>
        Finset.disjoint_left.mp hd (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1)
    have hu : cut (jumps U ∪ jumps V) = cut (jumps U) ∪ cut (jumps V) := by
      ext i
      simp only [cut, Finset.mem_filter, Finset.mem_union]
      tauto
    have ht := rank (⊤ : Spaces R)
    have htop : (⊤ : Spaces R) t ⊓ stepSpace R t k = stepSpace R t k :=
      inf_eq_right.mpr le_top
    rw [jumps_top, htop] at ht
    rw [← rank U, ← rank V, ← size_union hd' t, ← hu, he, ht]

end BLMMRPrimitive.Flags
