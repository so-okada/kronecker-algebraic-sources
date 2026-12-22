import KroneckerBLMMRFlagShear
import KroneckerBLMMRFlagOrbits

/-!
# Isomorphisms from proportional extension classes

Multiplying the quotient coordinates by a nonzero scalar and adding a
filtered map to the subobject coordinates realizes the relation between
the two off-diagonal blocks. The two adapted splittings may differ.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Adapted

variable {m : ℕ} {R S T : Finset Label} {U U' : Spaces R}

private def shear (r : ℂ) (hr : r ≠ 0) (f : Changes S T) (t : Bool) :
    (Fibre S t × Fibre T t) ≃ₗ[ℂ] (Fibre S t × Fibre T t) where
  toFun p := (r • p.1, p.2 + filterMap f t p.1)
  invFun p := (r⁻¹ • p.1, p.2 - filterMap f t (r⁻¹ • p.1))
  left_inv p := by simp [smul_smul, hr]
  right_inv p := by simp [smul_smul, hr]
  map_add' p q := by
    apply Prod.ext
    · exact smul_add r p.1 q.1
    · change p.2 + q.2 + filterMap f t (p.1 + q.1) =
        (p.2 + filterMap f t p.1) + (q.2 + filterMap f t q.1)
      rw [map_add, add_add_add_comm]
  map_smul' a p := by
    apply Prod.ext
    · exact smul_comm r a p.1
    · change a • p.2 + filterMap f t (a • p.1) = a • (p.2 + filterMap f t p.1)
      rw [map_smul, smul_add]

variable {d : Adapted R S T U} {d' : Adapted R S T U'}
    {A A' : Blocks m R R} {B : Blocks m S S} {C : Blocks m T T} {u v : Blocks m S T}

private theorem shear_arrow (r : ℂ) (f : Changes S T) (hf : coboundary B C f = u - r • v)
    (j : Fin m) (x : Fibre S true) (y : Fibre T true) :
    (offMap u j x + arrowMap C j y) + filterMap f false (arrowMap B j x) =
      offMap v j (r • x) + arrowMap C j (y + filterMap f true x) := by
  have he := offMap_coboundary B C f j x
  rw [hf, offMap_sub_smul] at he
  rw [map_smul, map_add, sub_eq_iff_eq_add.mp he]
  let a := arrowMap C j (filterMap f true x)
  let b := filterMap f false (arrowMap B j x)
  let c := r • offMap v j x
  let z := arrowMap C j y
  change (a - b + c + z) + b = c + (z + a)
  calc
    _ = c + (z + (a - b + b)) := by ac_rfl
    _ = _ := by rw [sub_add_cancel]

/-- The induced isomorphism takes the specified subobject onto the other one. -/
theorem Triangular.iso_of_class_sub (h : d.Triangular A B C u)
    (h' : d'.Triangular A' B C v) (r : ℂ) (hr : r ≠ 0)
    (he : extensionClass B C u = r • extensionClass B C v) :
    ∃ g : ∀ t, Fibre R t ≃ₗ[ℂ] Fibre R t,
      (∀ t i x, g t x ∈ stepSpace R t i ↔ x ∈ stepSpace R t i) ∧
      (∀ j x, g false (arrowMap A j x) = arrowMap A' j (g true x)) ∧
      (∀ t x, g t x ∈ U' t ↔ x ∈ U t) := by
  have hz : extensionClass B C (u - r • v) = 0 := by
    rw [map_sub, map_smul, he, sub_self]
  obtain ⟨f, hf⟩ := (extension_zero B C _).mp hz
  let g (t : Bool) := (d.e t).trans ((shear r hr f t).trans (d'.e t).symm)
  have hg (t : Bool) (x : Fibre R t) :
      d'.e t (g t x) = (r • (d.e t x).1, (d.e t x).2 + filterMap f t (d.e t x).1) :=
    (d'.e t).apply_symm_apply (shear r hr f t (d.e t x))
  refine ⟨g, ?_, ?_, ?_⟩
  · intro t i x
    rw [d'.step, hg, d.step]
    constructor
    · rintro ⟨h₁,h₂⟩
      have hx : (d.e t x).1 ∈ stepSpace S t i := by
        simpa [smul_smul, hr] using (stepSpace S t i).smul_mem r⁻¹ h₁
      change (d.e t x).2 + filterMap f t (d.e t x).1 ∈ stepSpace T t i at h₂
      have hy := (stepSpace T t i).sub_mem h₂ (filterMap_step f t i _ hx)
      exact ⟨hx, by simpa only [add_sub_cancel_right] using hy⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨(stepSpace S t i).smul_mem r h₁,
        (stepSpace T t i).add_mem h₂ (filterMap_step f t i _ h₁)⟩
  · intro j x
    apply (d'.e false).injective
    rw [hg, h, h', hg]
    apply Prod.ext
    · exact (map_smul (arrowMap B j) r (d.e true x).1).symm
    · exact shear_arrow r f hf j (d.e true x).1 (d.e true x).2
  · intro t x
    rw [d'.sub, hg, d.sub]
    change r • (d.e t x).1 = 0 ↔ (d.e t x).1 = 0
    constructor
    · intro hz'
      simpa [smul_smul, hr] using congrArg (fun y : Fibre S t => r⁻¹ • y) hz'
    · intro hx
      rw [hx, smul_zero]

/-- Proportional extension classes give the same filtered orbit. -/
theorem Triangular.iso_of_class (h : d.Triangular A B C u)
    (h' : d'.Triangular A' B C v) (r : ℂ) (hr : r ≠ 0)
    (he : extensionClass B C u = r • extensionClass B C v) :
    FilteredIso A A' := by
  obtain ⟨g, hs, ha, _⟩ := h.iso_of_class_sub h' r hr he
  exact ⟨g, hs, ha⟩

end BLMMRPrimitive.Flags.Adapted
end
