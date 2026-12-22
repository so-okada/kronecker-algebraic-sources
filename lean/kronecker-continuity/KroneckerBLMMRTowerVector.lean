import KroneckerBLMMRTowerModel

/-!
# Continuous changes of basis over a coordinate chart

Move the prescribed basis vector to the pivot position, then replace
the pivot column by the chosen vector. The inverse of the second map
uses only division by the nonvanishing pivot coordinate.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

variable {α : Type}

private def permuteCoordinates (e : α ≃ α) : (α → ℂ) ≃ₗ[ℂ] (α → ℂ) where
  toFun x k := x (e.symm k)
  invFun x k := x (e k)
  left_inv x := funext fun k => congrArg x (e.symm_apply_apply k)
  right_inv x := funext fun k => congrArg x (e.apply_symm_apply k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def replaceColumn [DecidableEq α] (j : α) (v : {v : α → ℂ // v j ≠ 0}) :
    (α → ℂ) ≃ₗ[ℂ] (α → ℂ) :=
  let d : α → ℂ := v.val - Pi.single j 1
  have hd : d j = v.val j - 1 := by simp [d]
  { toFun := fun x => x + x j • d
    invFun := fun x => x - (x j / v.val j) • d
    left_inv := by
      intro x
      have h : (x + x j • d) j = x j * v.val j := by
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd]
        ring
      change x + x j • d - ((x + x j • d) j / v.val j) • d = x
      rw [h, mul_div_cancel_right₀ _ v.property, add_sub_cancel_right]
    right_inv := by
      intro x
      have h : (x - (x j / v.val j) • d) j = x j / v.val j := by
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hd, mul_sub,
          div_mul_cancel₀ _ v.property, mul_one, sub_sub_cancel]
      change x - (x j / v.val j) • d + (x - (x j / v.val j) • d) j • d = x
      rw [h, sub_add_cancel]
    map_add' := by
      intro x y
      change x + y + (x + y) j • d = (x + x j • d) + (y + y j • d)
      rw [Pi.add_apply, add_smul]
      abel
    map_smul' := by
      intro c x
      change c • x + (c • x) j • d = c • (x + x j • d)
      rw [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul] }

theorem vector_family [Fintype α] [DecidableEq α] (i j : α) :
    ∃ g : {v : α → ℂ // v j ≠ 0} → ((α → ℂ) ≃ₗ[ℂ] (α → ℂ)),
      (∀ v, g v (Pi.single i 1) = v.val) ∧
      Continuous (fun z : {v : α → ℂ // v j ≠ 0} × (α → ℂ) => g z.1 z.2) ∧
      Continuous (fun z : {v : α → ℂ // v j ≠ 0} × (α → ℂ) => (g z.1).symm z.2) := by
  let e := Equiv.swap i j
  let p := permuteCoordinates e
  have he : e i = j := by simp [e]
  have hp : p (Pi.single i 1) = Pi.single j 1 := by
    funext k
    change (Pi.single i (1 : ℂ) : α → ℂ) (e.symm k) = (Pi.single j (1 : ℂ) : α → ℂ) k
    have h : e.symm k = i ↔ k = j := by
      rw [← he]
      exact e.symm_apply_eq
    simp only [Pi.single_apply, h]
  let Z := {v : α → ℂ // v j ≠ 0} × (α → ℂ)
  have hd : Continuous (fun z : Z => z.1.val - Pi.single j 1) :=
    continuous_fst.subtypeVal.sub continuous_const
  refine ⟨fun v => p.trans (replaceColumn j v), ?_, ?_, ?_⟩
  · intro v
    rw [LinearEquiv.trans_apply, hp]
    change (Pi.single j 1 : α → ℂ) + (Pi.single j (1 : ℂ) : α → ℂ) j •
      (v.val - Pi.single j 1) = v.val
    rw [Pi.single_eq_same, one_smul, add_comm, sub_add_cancel]
  · have hc : Continuous (fun z : Z => p z.2) :=
      p.toLinearMap.continuous_of_finiteDimensional.comp continuous_snd
    exact hc.add (((continuous_apply j).comp hc).smul hd)
  · have hq : Continuous (fun z : Z => z.2 j / z.1.val j) :=
      ((continuous_apply j).comp continuous_snd).div
        ((continuous_apply j).comp continuous_fst.subtypeVal) (fun z => z.1.property)
    exact p.symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_snd.sub (hq.smul hd))

end BLMMRPrimitive.Flags.Tower
end
