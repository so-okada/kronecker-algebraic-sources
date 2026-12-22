import KroneckerBLMMRFlagSplitModel

/-!
# Intervals of subspaces in adapted coordinates

Restriction to the second summand recovers every subspace contained
in the subobject. Restriction to the first summand recovers a subspace
containing the subobject, since the discarded component belongs to it.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
namespace Adapted

variable {R S T : Finset Label} {U : Spaces R} (d : Adapted R S T U)

private def lowerBack (W : Spaces R) : Spaces T :=
  fun t => (W t).comap ((d.e t).symm.toLinearMap.comp
    (LinearMap.inr ℂ (Fibre S t) (Fibre T t)))

private def upperBack (W : Spaces R) : Spaces S :=
  fun t => (W t).comap ((d.e t).symm.toLinearMap.comp
    (LinearMap.inl ℂ (Fibre S t) (Fibre T t)))

private theorem lowerBack_lower (V : Spaces T) : d.lowerBack (d.lower V) = V := by
  funext t
  ext x
  change (d.e t).symm (0, x) ∈ d.lower V t ↔ x ∈ V t
  rw [d.mem_lower, LinearEquiv.apply_symm_apply]
  simp

private theorem upperBack_upper (V : Spaces S) : d.upperBack (d.upper V) = V := by
  funext t
  ext x
  change (d.e t).symm (x, 0) ∈ d.upper V t ↔ x ∈ V t
  rw [d.mem_upper, LinearEquiv.apply_symm_apply]

private theorem lower_lowerBack (W : Spaces R) (h : W ≤ U) :
    d.lower (d.lowerBack W) = W := by
  funext t
  ext x
  rw [d.mem_lower]
  change (d.e t x).1 = 0 ∧ (d.e t).symm (0, (d.e t x).2) ∈ W t ↔ x ∈ W t
  have eq (h0 : (d.e t x).1 = 0) : (d.e t).symm (0, (d.e t x).2) = x := by
    rw [← h0]
    exact (d.e t).symm_apply_apply x
  constructor
  · rintro ⟨h0, hx⟩
    rwa [eq h0] at hx
  · intro hx
    have h0 := (d.sub t x).mp (h t hx)
    refine ⟨h0, ?_⟩
    rwa [eq h0]

private theorem upper_upperBack (W : Spaces R) (h : U ≤ W) :
    d.upper (d.upperBack W) = W := by
  funext t
  ext x
  rw [d.mem_upper]
  let z := (d.e t).symm ((d.e t x).1, 0)
  change z ∈ W t ↔ x ∈ W t
  have hz : x - z ∈ W t := by
    apply h t
    apply (d.sub t _).mpr
    rw [map_sub, show d.e t z = ((d.e t x).1, 0) from (d.e t).apply_symm_apply _]
    simp
  constructor
  · intro hx
    simpa only [sub_add_cancel] using (W t).add_mem hz hx
  · intro hx
    simpa only [sub_sub_cancel] using (W t).sub_mem hx hz

/-- Subspaces of the subobject give precisely the lower interval. -/
def lowerEquiv : Spaces T ≃o Set.Iic U where
  toFun V := ⟨d.lower V, by
    change d.lower V ≤ U
    intro t x hx
    exact (d.sub t x).mpr ((d.mem_lower V t x).mp hx).1⟩
  invFun W := d.lowerBack W.val
  left_inv := d.lowerBack_lower
  right_inv W := Subtype.ext (d.lower_lowerBack W.val W.property)
  map_rel_iff' := by
    intro V W
    change d.lower V ≤ d.lower W ↔ V ≤ W
    constructor
    · intro h
      rw [← d.lowerBack_lower V, ← d.lowerBack_lower W]
      intro t x hx
      exact h t (show (d.e t).symm (0, x) ∈ d.lower V t from hx)
    · intro h t x hx
      obtain ⟨h0, hV⟩ := (d.mem_lower V t x).mp hx
      exact (d.mem_lower W t x).mpr ⟨h0, h t hV⟩

@[simp] theorem lowerEquiv_apply (V : Spaces T) :
    (d.lowerEquiv V).val = d.lower V := rfl

/-- Subspaces of the quotient give precisely the upper interval. -/
def upperEquiv : Spaces S ≃o Set.Ici U where
  toFun V := ⟨d.upper V, by
    change U ≤ d.upper V
    intro t x hx
    apply (d.mem_upper V t x).mpr
    rw [(d.sub t x).mp hx]
    exact (V t).zero_mem⟩
  invFun W := d.upperBack W.val
  left_inv := d.upperBack_upper
  right_inv W := Subtype.ext (d.upper_upperBack W.val W.property)
  map_rel_iff' := by
    intro V W
    change d.upper V ≤ d.upper W ↔ V ≤ W
    constructor
    · intro h
      rw [← d.upperBack_upper V, ← d.upperBack_upper W]
      intro t x hx
      exact h t (show (d.e t).symm (x, 0) ∈ d.upper V t from hx)
    · intro h t x hx
      exact (d.mem_upper W t x).mpr (h t ((d.mem_upper V t x).mp hx))

@[simp] theorem upperEquiv_apply (V : Spaces S) :
    (d.upperEquiv V).val = d.upper V := rfl

end Adapted
end BLMMRPrimitive.Flags
end
