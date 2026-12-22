import CADProjection

/-!
# Products of cells

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti

/-- A product along a base coordinate lifts across a complete section or
sector. The height is read from the tail in the ambient coordinate space. -/
theorem lift_cell_product {n k : ℕ} {C : Set (Fin n → ℝ)}
    {θ : Fin k → C → ℝ} (hs : IsSemialgebraicStack C θ)
    {E : Set (Fin (n + 1) → ℝ)} (he : E ∈ stackCells C θ)
    {F : Type} [TopologicalSpace F] {B : Set ℝ} (e : C ≃ₜ F × B)
    (h : (Fin n → ℝ) → ℝ) (hp : ∀ x, (e x).2.val = h x.val)
    (hn : C.Nonempty) :
    ∃ A : Set (F × ℝ), ∃ u : E ≃ₜ A × B, ∀ z, (u z).2.val = h (Fin.tail z.val) := by
  obtain ⟨x, hx⟩ := hn
  have ht := semialgebraic_stack_product e (e ⟨x, hx⟩).2 hs {E} (singleton_subset_iff.mpr he)
  rw [sUnion_singleton] at ht
  obtain ⟨A, u, hu⟩ := ht
  have eq : E ∩ Fin.tail ⁻¹' C = E := by
    apply inter_eq_self_of_subset_left
    intro z hz
    change Fin.tail z ∈ C
    rw [← image_tail_of_mem_stackCells hs.strictMono he]
    exact mem_image_of_mem _ hz
  let j := (Homeomorph.setCongr eq.symm).trans (cylinderChart C E)
  exact ⟨A, j.trans u, fun z => (congrArg Subtype.val (hu (j z))).trans (hp (j z).val.1)⟩

/-- Each cell in every positive dimension is a product over its last coordinate. -/
theorem cad_cell_product {n : ℕ} {D : Set (Set (Fin (n + 1) → ℝ))}
    (hd : IsCAD (n + 1) D) {E : Set (Fin (n + 1) → ℝ)} (he : E ∈ D) :
    ∃ B : Set ℝ, ∃ F : Type, ∃ _ : TopologicalSpace F,
      ∃ e : E ≃ₜ F × B, ∀ z, (e z).2.val = z.val (Fin.last n) := by
  induction n with
  | zero =>
    let B : Set ℝ := {s | (fun _ : Fin 1 => s) ∈ E}
    have eq (x : Fin 1 → ℝ) : (fun _ : Fin 1 => x 0) = x := by
      funext i
      rw [show i = 0 by omega]
    let e : E ≃ₜ Unit × B :=
      { toFun := fun z => ((), ⟨z.val 0, show (fun _ : Fin 1 => z.val 0) ∈ E from
          (eq z.val).symm ▸ z.property⟩)
        invFun := fun z => ⟨fun _ => z.2.val, z.2.property⟩
        left_inv := fun z => Subtype.ext (eq z.val)
        right_inv := fun _ => rfl
        continuous_toFun := continuous_const.prodMk (((continuous_apply 0).comp continuous_subtypeVal).subtype_mk _)
        continuous_invFun := (continuous_pi fun _ => continuous_subtypeVal.comp continuous_snd).subtype_mk _ }
    exact ⟨B, Unit, inferInstance, e, fun _ => rfl⟩
  | succ n ih =>
    cases hd with
    | succ k θ hb hs =>
      obtain ⟨C, hc, he'⟩ := mem_iUnion₂.mp he
      obtain ⟨B, F, tF, e, hp⟩ := ih hb hc
      obtain ⟨A, u, hu⟩ := lift_cell_product (hs C hc) he' e
        (fun y => y (Fin.last n)) hp (hb.isConnected hc).nonempty
      exact ⟨B, A, inferInstance, u, hu⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.lift_cell_product
#print axioms KingDimcaExperiment.cad_cell_product
