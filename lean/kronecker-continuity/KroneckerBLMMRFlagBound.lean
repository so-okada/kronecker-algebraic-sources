import KroneckerBLMMRFlagStability

/-!
# A uniform bound on the weight of a pair of subspaces

Both a central subspace and its intersection with any flag step have
dimension at most that of the ambient fibre. The resulting bound depends
only on the parameter and the labels, and needs no invariance hypothesis.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module
open scoped BigOperators

def Parameter.bound (θ : Parameter) (S : Finset Label) : ℤ :=
  (∑ t : Bool, |θ.terminal t| * (finrank ℂ (Fibre S t) : ℤ)) +
    ∑ i ∈ θ.steps, |θ.coeff i| * (finrank ℂ (Fibre S i.1) : ℤ)

private theorem weighted_dim_bound {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (a : ℤ) (U : Submodule ℂ V) :
    |a * (finrank ℂ U : ℤ)| ≤ |a| * (finrank ℂ V : ℤ) := by
  have h : (0 : ℤ) ≤ (finrank ℂ U : ℤ) := Nat.cast_nonneg _
  rw [abs_mul, abs_of_nonneg h]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact_mod_cast U.finrank_le

theorem Parameter.wt_bound (θ : Parameter) {S : Finset Label} (U : Spaces S) :
    |θ.wt U| ≤ θ.bound S := by
  unfold Parameter.wt Parameter.bound
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro t _
    exact weighted_dim_bound (θ.terminal t) (U t)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    exact weighted_dim_bound (θ.coeff i) (U i.1 ⊓ stepSpace S i.1 i.2)

theorem Parameter.bound_nonneg (θ : Parameter) (S : Finset Label) :
    0 ≤ θ.bound S :=
  (abs_nonneg _).trans (θ.wt_bound (⊥ : Spaces S))

end BLMMRPrimitive.Flags
end
