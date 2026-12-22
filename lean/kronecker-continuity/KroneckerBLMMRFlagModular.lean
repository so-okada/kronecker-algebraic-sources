import KroneckerBLMMRFlagStability

/-!
# Intersections and sums of invariant pairs

The dimension formula gives equality at the two central spaces. At a
flag step the sum of the two intersections is contained in the intersection
with the sum. The nonnegative step coefficients preserve this inequality.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

theorem Invariant.inf {m : ℕ} {S : Finset Label} {A : Blocks m S S} {U V : Spaces S}
    (hu : Invariant A U) (hv : Invariant A V) : Invariant A (U ⊓ V) := by
  intro e x hx
  change x ∈ U true ⊓ V true at hx
  exact ⟨hu e x hx.1, hv e x hx.2⟩

theorem Invariant.sup {m : ℕ} {S : Finset Label} {A : Blocks m S S} {U V : Spaces S}
    (hu : Invariant A U) (hv : Invariant A V) : Invariant A (U ⊔ V) := by
  intro e x hx
  have h : U true ⊔ V true ≤ (U false ⊔ V false).comap (arrowMap A e) := by
    apply sup_le
    · intro y hy
      change arrowMap A e y ∈ U false ⊔ V false
      exact Submodule.mem_sup_left (hu e y hy)
    · intro y hy
      change arrowMap A e y ∈ U false ⊔ V false
      exact Submodule.mem_sup_right (hv e y hy)
  exact h hx

private theorem step_supermodular {E : Type} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (U V P : Submodule ℂ E) :
    finrank ℂ (U ⊓ P : Submodule ℂ E) + finrank ℂ (V ⊓ P : Submodule ℂ E) ≤
      finrank ℂ ((U ⊓ V) ⊓ P : Submodule ℂ E) +
      finrank ℂ ((U ⊔ V) ⊓ P : Submodule ℂ E) := by
  have hs : (U ⊓ P) ⊔ (V ⊓ P) ≤ (U ⊔ V) ⊓ P :=
    sup_le (le_inf (le_trans inf_le_left le_sup_left) inf_le_right)
      (le_inf (le_trans inf_le_left le_sup_right) inf_le_right)
  have hi : (U ⊓ P) ⊓ (V ⊓ P) = (U ⊓ V) ⊓ P := by
    ext x
    simp only [Submodule.mem_inf]
    tauto
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, hi, add_comm]
  exact add_le_add le_rfl (Submodule.finrank_mono hs)

theorem Parameter.supermodular (θ : Parameter) {S : Finset Label} (U V : Spaces S) :
    θ.wt U + θ.wt V ≤ θ.wt (U ⊓ V) + θ.wt (U ⊔ V) := by
  unfold Parameter.wt
  conv_lhs => rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  conv_rhs => rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply add_le_add
  · apply le_of_eq
    refine Finset.sum_congr rfl ?_
    intro t _
    have he : finrank ℂ (U t) + finrank ℂ (V t) =
        finrank ℂ ((U ⊓ V) t) + finrank ℂ ((U ⊔ V) t) :=
      (Submodule.finrank_sup_add_finrank_inf_eq (U t) (V t)).symm.trans (Nat.add_comm _ _)
    rw [← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add, he]
  · apply Finset.sum_le_sum
    intro i hi
    rw [← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ (θ.nonneg i hi)
    exact_mod_cast step_supermodular (U i.1) (V i.1) (stepSpace S i.1 i.2)

end BLMMRPrimitive.Flags
end
