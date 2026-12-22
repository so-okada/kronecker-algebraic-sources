import KroneckerBLMMRFlagIsoBlocks
import KroneckerBLMMRFlagScalar
import KroneckerBLMMRFlagShear

/-!
# Scalar action on an extension class

For two stable endpoints the diagonal maps act by nonzero scalars
a and c. The lower block of the arrow relation says that c • u − a • v
is a coboundary. Passing to the quotient gives the ratio c⁻¹a.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {S T : Finset Label}

private theorem automorphism_scalar {θ : Parameter} {B : Blocks m S S}
    (hS : S.Nonempty) (hB : θ.Stable B)
    (g : ∀ t, Fibre S t ≃ₗ[ℂ] Fibre S t)
    (hs : ∀ t k x, g t x ∈ stepSpace S t k ↔ x ∈ stepSpace S t k)
    (hg : ∀ j x, g false (arrowMap B j x) = arrowMap B j (g true x)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ t x, g t x = a • x := by
  obtain ⟨a,ha⟩ := stable_scalar hB (fun t => (g t).toLinearMap)
    (fun t k x => (hs t k x).mpr) hg
  have he : ∀ t x, g t x = a • x := ha
  refine ⟨a, ?_, he⟩
  intro hz
  obtain ⟨i,hi⟩ := hS
  let p : ↥(part i.1 S) := ⟨i, Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  have h0 : g i.1 (fun _ => 1) = g i.1 0 := by
    rw [he, hz, zero_smul, map_zero]
  exact one_ne_zero (congrFun ((g i.1).injective h0) p)

private theorem offMap_smul (u : Blocks m S T) (a : ℂ) (j : Fin m) (x : Fibre S true) :
    offMap (a • u) j x = a • offMap u j x := by
  funext k
  simp only [offMap_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

variable {B : Blocks m S S} {C : Blocks m T T} {u v : Blocks m S T}

/-- A filtered block isomorphism over fixed stable endpoints carries
the two extension classes to the same scalar orbit. -/
theorem BlockIso.class_scalar (F : BlockIso S T) {θ : Parameter}
    (hS : S.Nonempty) (hT : T.Nonempty) (hB : θ.Stable B) (hC : θ.Stable C)
    (hb : ∀ j x, F.b false (arrowMap B j x) = arrowMap B j (F.b true x))
    (hc : ∀ j y, F.c false (arrowMap C j y) = arrowMap C j (F.c true y))
    (hf : ∀ j x, F.f false (arrowMap B j x) + F.c false (offMap u j x) =
      offMap v j (F.b true x) + arrowMap C j (F.f true x)) :
    ∃ r : ℂ, r ≠ 0 ∧ extensionClass B C u = r • extensionClass B C v := by
  obtain ⟨a,ha,eb⟩ := automorphism_scalar hS hB F.b F.bstep hb
  obtain ⟨c,hc',ec⟩ := automorphism_scalar hT hC F.c F.cstep hc
  obtain ⟨z,hz⟩ := exists_change F.f F.fstep
  have hd : coboundary B C z = c • u - a • v := by
    apply offMap_ext
    intro j x
    have he := hf j x
    rw [ec, eb, map_smul] at he
    rw [offMap_coboundary, hz true, hz false, offMap_sub_smul, offMap_smul,
      sub_eq_iff_eq_add, add_comm, ← add_sub_assoc, he, add_sub_cancel_left]
  have he := (extension_zero B C (c • u - a • v)).mpr ⟨z,hd⟩
  rw [map_sub, map_smul, map_smul, sub_eq_zero] at he
  refine ⟨c⁻¹ * a, mul_ne_zero (inv_ne_zero hc') ha, ?_⟩
  rw [mul_smul, ← he, ← mul_smul, inv_mul_cancel₀ hc', one_smul]

end BLMMRPrimitive.Flags
