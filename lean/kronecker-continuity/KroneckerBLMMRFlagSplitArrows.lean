import KroneckerBLMMRFlagSplitModel

/-!
# Central arrows in coordinates adapted to an invariant pair

Invariance kills the component from the second summand into the first.
The other three blocks are arbitrary. Conjugating their triangular
matrix back by the two coordinate maps gives the inverse construction.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {R S T : Finset Label} {U : Spaces R}

private def arrowEntries (f : Fin m → Fibre S true →ₗ[ℂ] Fibre T false) :
    Blocks m S T :=
  fun j i k => LinearMap.toMatrix' (f j) k i

private theorem arrowEntries_diag (f : Fin m → Fibre S true →ₗ[ℂ] Fibre S false)
    (j : Fin m) : arrowMap (arrowEntries f) j = f j := by
  change Matrix.toLin' (LinearMap.toMatrix' (f j)) = _
  simp only [Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']

private theorem arrowEntries_off (f : Fin m → Fibre S true →ₗ[ℂ] Fibre T false)
    (j : Fin m) : offMap (arrowEntries f) j = f j := by
  change Matrix.toLin' (LinearMap.toMatrix' (f j)) = _
  simp only [Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']

namespace Adapted
variable (d : Adapted R S T U)

theorem triangular {A : Blocks m R R} (hi : Invariant A U) :
    ∃ (B : Blocks m S S) (C : Blocks m T T) (u : Blocks m S T),
      d.Triangular A B C u := by
  let M : Fin m → (Fibre S true × Fibre T true) →ₗ[ℂ] (Fibre S false × Fibre T false) :=
    fun j => (d.e false).toLinearMap.comp ((arrowMap A j).comp (d.e true).symm.toLinearMap)
  have hz (j : Fin m) (z : Fibre T true) : (M j (0, z)).1 = 0 := by
    have hx : (d.e true).symm (0, z) ∈ U true := by
      apply (d.sub true _).mpr
      exact congrArg Prod.fst ((d.e true).apply_symm_apply (0, z))
    exact (d.sub false _).mp (hi j _ hx)
  have decomp (j : Fin m) (y : Fibre S true × Fibre T true) :
      M j y = ((M j (y.1, 0)).1, (M j (y.1, 0)).2 + (M j (0, y.2)).2) := by
    have h : M j y = M j (y.1, 0) + M j (0, y.2) := by
      rw [← map_add]
      apply congrArg (M j)
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    rw [h]
    apply Prod.ext
    · change (M j (y.1, 0)).1 + (M j (0, y.2)).1 = (M j (y.1, 0)).1
      rw [hz, add_zero]
    · rfl
  let b : Fin m → Fibre S true →ₗ[ℂ] Fibre S false :=
    fun j => (LinearMap.fst ℂ (Fibre S false) (Fibre T false)).comp
      ((M j).comp (LinearMap.inl ℂ (Fibre S true) (Fibre T true)))
  let c : Fin m → Fibre T true →ₗ[ℂ] Fibre T false :=
    fun j => (LinearMap.snd ℂ (Fibre S false) (Fibre T false)).comp
      ((M j).comp (LinearMap.inr ℂ (Fibre S true) (Fibre T true)))
  let v : Fin m → Fibre S true →ₗ[ℂ] Fibre T false :=
    fun j => (LinearMap.snd ℂ (Fibre S false) (Fibre T false)).comp
      ((M j).comp (LinearMap.inl ℂ (Fibre S true) (Fibre T true)))
  refine ⟨arrowEntries b, arrowEntries c, arrowEntries v, ?_⟩
  intro j x
  rw [arrowEntries_diag, arrowEntries_diag, arrowEntries_off]
  have he : d.e false (arrowMap A j x) = M j (d.e true x) := by
    change _ = d.e false (arrowMap A j ((d.e true).symm (d.e true x)))
    rw [LinearEquiv.symm_apply_apply]
  rw [he]
  exact decomp j (d.e true x)

def assemble (B : Blocks m S S) (C : Blocks m T T) (u : Blocks m S T) :
    Blocks m R R :=
  let M (j : Fin m) : (Fibre S true × Fibre T true) →ₗ[ℂ] (Fibre S false × Fibre T false) :=
    ((arrowMap B j).comp (LinearMap.fst ℂ (Fibre S true) (Fibre T true))).prod
      (((offMap u j).comp (LinearMap.fst ℂ (Fibre S true) (Fibre T true))) +
        ((arrowMap C j).comp (LinearMap.snd ℂ (Fibre S true) (Fibre T true))))
  arrowEntries fun j => (d.e false).symm.toLinearMap.comp ((M j).comp (d.e true).toLinearMap)

theorem assemble_triangular (B : Blocks m S S) (C : Blocks m T T) (u : Blocks m S T) :
    d.Triangular (d.assemble B C u) B C u := by
  intro j x
  rw [assemble, arrowEntries_diag]
  change d.e false ((d.e false).symm
    (arrowMap B j (d.e true x).1,
      offMap u j (d.e true x).1 + arrowMap C j (d.e true x).2)) = _
  rw [LinearEquiv.apply_symm_apply]

theorem build (B : Blocks m S S) (C : Blocks m T T) (u : Blocks m S T) :
    ∃ A, d.Triangular A B C u :=
  ⟨d.assemble B C u, d.assemble_triangular B C u⟩

end Adapted
end BLMMRPrimitive.Flags
end
