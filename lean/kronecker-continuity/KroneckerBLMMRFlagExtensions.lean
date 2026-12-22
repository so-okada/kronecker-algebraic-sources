import KroneckerBLMMRFlagCoboundary

/-!
# Changes of adapted splittings and their quotient

These computations take place at a fixed pair of endpoint matrices.
No assertion here identifies a projective space with a moduli locus.
The rank computation includes the kernel term if the filtered Hom
space is nonzero.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module
variable {m : ℕ} {S T : Finset Label}

theorem changes_dim (S T : Finset Label) :
    finrank ℂ (Changes S T) = (allowed S T).card := by
  simp [Changes]

theorem blocks_dim (m : ℕ) (S T : Finset Label) :
    finrank ℂ (Blocks m S T) = m * size true S * size false T := by
  simp [Blocks, Module.finrank_pi_fintype, size, mul_assoc]

variable (A : Blocks m S S) (C : Blocks m T T)

abbrev ExtensionSpace := Blocks m S T ⧸ LinearMap.range (coboundary A C)

def extensionClass : Blocks m S T →ₗ[ℂ] ExtensionSpace A C :=
  (LinearMap.range (coboundary A C)).mkQ

theorem extension_zero (u : Blocks m S T) :
    extensionClass A C u = 0 ↔ ∃ f : Changes S T, coboundary A C f = u := by
  rw [extensionClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

/-- The scalar is nonzero and the difference of representatives is
the change in the off-diagonal block induced by a filtered splitting. -/
theorem projective_eq (u v : Blocks m S T)
    (hu : extensionClass A C u ≠ 0) (hv : extensionClass A C v ≠ 0) :
    Projectivization.mk ℂ (extensionClass A C u) hu =
      Projectivization.mk ℂ (extensionClass A C v) hv ↔
    ∃ c : ℂ, c ≠ 0 ∧ ∃ f : Changes S T, coboundary A C f = u - c • v := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, hc⟩
    have hn : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hc
      exact hu hc.symm
    refine ⟨c, hn, (extension_zero A C _).mp ?_⟩
    rw [map_sub, map_smul, hc, sub_self]
  · rintro ⟨c, _, hf⟩
    have hz := (extension_zero A C (u - c • v)).mpr hf
    rw [map_sub, map_smul, sub_eq_zero] at hz
    exact ⟨c, hz.symm⟩

/-- Euler form calculation without a vanishing hypothesis. -/
theorem extension_dim (r s : ℕ) :
    (finrank ℂ (ExtensionSpace A C) : ℤ) =
      (finrank ℂ (LinearMap.ker (coboundary A C)) : ℤ) - (kronecker m r s).B S T := by
  have h₁ := (LinearMap.range (coboundary A C)).finrank_quotient_add_finrank
  have h₂ := (coboundary A C).finrank_range_add_finrank_ker
  rw [blocks_dim] at h₁
  rw [changes_dim] at h₂
  rw [form_eq_card, ← Nat.cast_mul, ← Nat.cast_mul]
  unfold ExtensionSpace
  omega

theorem extension_dim_of_injective (r s : ℕ) (h : Function.Injective (coboundary A C)) :
    (finrank ℂ (ExtensionSpace A C) : ℤ) = -(kronecker m r s).B S T := by
  rw [extension_dim A C r s, LinearMap.ker_eq_bot.mpr h]
  simp

end BLMMRPrimitive.Flags
end
