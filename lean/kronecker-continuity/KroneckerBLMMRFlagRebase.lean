import KroneckerBLMMRFlagPresentation
import KroneckerBLMMRFlagInvariance

/-!
# Choosing representatives of the two diagonal orbits

Transport the quotient and subobject coordinates independently.
The new off-diagonal block is obtained by precomposing with the
inverse source map on the quotient and postcomposing with the sink
map on the subobject. Splitting depends only on the original pair.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {R S T : Finset Label} {w : Label → ℚ} {c : ℚ}
    {A : Blocks m R R}

/-- Any representatives of the diagonal orbits give another nonsplit
presentation with the same subobject. -/
theorem Presentation.rebase (p : Presentation w c S T A)
    {B : Blocks m S S} {C : Blocks m T T}
    (hB : FilteredIso p.left B) (hC : FilteredIso p.right C) :
    ∃ (d : Adapted R S T p.sub) (v : Blocks m S T),
      d.Triangular A B C v ∧ extensionClass B C v ≠ 0 := by
  obtain ⟨g, hg, hgb⟩ := hB
  obtain ⟨h, hh, hhc⟩ := hC
  let d : Adapted R S T p.sub :=
    { e := fun t => (p.coords.e t).trans ((g t).prodCongr (h t))
      sub := by
        intro t x
        change x ∈ p.sub t ↔ g t (p.coords.e t x).1 = 0
        rw [p.coords.sub]
        constructor
        · intro hx
          rw [hx, map_zero]
        · intro hx
          exact (g t).injective (hx.trans (map_zero (g t)).symm)
      step := by
        intro t k x
        change x ∈ stepSpace R t k ↔
          g t (p.coords.e t x).1 ∈ stepSpace S t k ∧ h t (p.coords.e t x).2 ∈ stepSpace T t k
        rw [hg, hh]
        exact p.coords.step t k x }
  let D : Fin m → Fibre S true →ₗ[ℂ] Fibre T false := fun j =>
    (h false).toLinearMap.comp ((offMap p.block j).comp (g true).symm.toLinearMap)
  let v : Blocks m S T := fun j i k => LinearMap.toMatrix' (D j) k i
  have hv (j : Fin m) : offMap v j = D j := by
    change Matrix.toLin' (LinearMap.toMatrix' (D j)) = _
    simp only [Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']
  have hv' (j : Fin m) (y : Fibre S true) :
      offMap v j (g true y) = h false (offMap p.block j y) := by
    rw [hv]
    change h false (offMap p.block j ((g true).symm (g true y))) = _
    rw [LinearEquiv.symm_apply_apply]
  have ht : d.Triangular A B C v := by
    intro j x
    change (g false (p.coords.e false (arrowMap A j x)).1,
        h false (p.coords.e false (arrowMap A j x)).2) =
      (arrowMap B j (g true (p.coords.e true x).1),
        offMap v j (g true (p.coords.e true x).1) + arrowMap C j (h true (p.coords.e true x).2))
    rw [p.triangular j x]
    simp only [hgb, map_add, hhc, hv']
  exact ⟨d, v, ht, fun hz =>
    p.nonzero (p.triangular.split_iff_zero.mp (ht.split_iff_zero.mpr hz))⟩

end BLMMRPrimitive.Flags
end
