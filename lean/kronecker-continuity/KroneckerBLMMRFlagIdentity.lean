import KroneckerBLMMRFlagPaired
import KroneckerBLMMRFlagScalar
import KroneckerBLMMRFlagShear

/-!
# The identity change and the scalar kernel

The identity on the two arms represents a nonzero change whenever there
is a jump. Applying the paired operator to this change recovers the
difference of the arrow tuples. At a stable diagonal pair the identity
spans the kernel.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {R : Finset Label}

private theorem exists_identity_change (R : Finset Label) :
    ∃ f : Changes R R, ∀ t, filterMap f t = LinearMap.id :=
  exists_change (fun t => (LinearMap.id : Fibre R t →ₗ[ℂ] Fibre R t))
    (fun _ _ _ hx => hx)

def unitChange (R : Finset Label) : Changes R R :=
  (exists_identity_change R).choose

theorem filterMap_unitChange (R : Finset Label) (t : Bool) :
    filterMap (unitChange R) t = LinearMap.id :=
  (exists_identity_change R).choose_spec t

theorem unitChange_ne (hr : R.Nonempty) : unitChange R ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := hr
  let a : ↥(part i.1 R) := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  have hz := (changeEntry_eq_zero_iff (unitChange R)).mpr h
  have hc := filterMap_column (unitChange R) i.1 a a
  rw [filterMap_unitChange, LinearMap.id_apply, ite_eq_left rfl, hz] at hc
  exact one_ne_zero hc

theorem paired_unit (B C : Blocks m R R) :
    paired m R (B,C) (unitChange R) = B - C := by
  have he : coboundary B C (unitChange R) = C - B := by
    apply offMap_ext
    intro j x
    rw [offMap_coboundary, filterMap_unitChange, filterMap_unitChange,
      LinearMap.id_apply, LinearMap.id_apply]
    change offMap C j x - offMap B j x = _
    simpa only [one_smul] using (offMap_sub_smul C B 1 j x).symm
  rw [paired_apply, he, neg_sub]

private theorem filterMap_sub_smul (f g : Changes R R) (c : ℂ) (t : Bool) (x : Fibre R t) :
    filterMap (f - c • g) t x = filterMap f t x - c • filterMap g t x := by
  have he (i j : Label) :
      changeEntry (f - c • g) i j = changeEntry f i j - c * changeEntry g i j := by
    by_cases h : (i,j) ∈ allowed R R <;> simp [changeEntry, h, smul_eq_mul]
  funext j
  simp only [filterMap_apply, he, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

theorem paired_kernel_scalar {θ : Parameter} {B : Blocks m R R} (hb : θ.Stable B)
    (f : Changes R R) (hf : paired m R (B,B) f = 0) :
    ∃ c : ℂ, f = c • unitChange R := by
  have hi := (coboundary_eq_zero_iff B B f).mp ((paired_eq_zero B B f).mp hf)
  obtain ⟨c,hc⟩ := stable_scalar hb (filterMap f) (filterMap_step f) (filterMap_commutes B B f hi)
  refine ⟨c, sub_eq_zero.mp (filterMap_zero (f - c • unitChange R) ?_)⟩
  intro t
  apply LinearMap.ext
  intro x
  rw [filterMap_sub_smul, hc, filterMap_unitChange, LinearMap.id_apply,
    sub_self, LinearMap.zero_apply]

end BLMMRPrimitive.Flags
end
