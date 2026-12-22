import StackTransport

/-!
# Products of stacks

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti

variable {X F T : Type} [TopologicalSpace X] [TopologicalSpace F] [TopologicalSpace T]

/-- Restrict a parameter-preserving change of coordinates to a product subset. -/
theorem restrict_product_coordinates_full (e : X ≃ₜ F × T) (S : Set X) (A : Set F)
    (h : ∀ x, x ∈ S ↔ (e x).1 ∈ A) :
    ∃ u : S ≃ₜ A × T, ∀ x, ((u x).1.val, (u x).2) = e x.val := by
  let j : A × T → F × T := fun z => (z.1.val, z.2)
  have hj : Continuous j := by unfold j; fun_prop
  have hs (z : A × T) : e.symm (j z) ∈ S := by
    rw [h, e.apply_symm_apply]
    exact z.1.property
  let u : S ≃ₜ A × T :=
    { toFun := fun x => (⟨(e x.val).1, (h _).mp x.property⟩, (e x.val).2)
      invFun := fun z => ⟨e.symm (j z), hs z⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := by
        intro z
        exact Prod.ext (Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (j z))))
          (congrArg (Prod.snd : F × T → T) (e.apply_symm_apply (j z)))
      continuous_toFun := by fun_prop
      continuous_invFun := (e.symm.continuous.comp hj).subtype_mk _ }
  exact ⟨u, fun _ => rfl⟩

theorem restrict_product_coordinates (e : X ≃ₜ F × T) (S : Set X) (A : Set F)
    (h : ∀ x, x ∈ S ↔ (e x).1 ∈ A) :
    ∃ u : S ≃ₜ A × T, ∀ x, (u x).2 = (e x.val).2 := by
  obtain ⟨u, hu⟩ := restrict_product_coordinates_full e S A h
  exact ⟨u, fun x => congrArg (Prod.snd : F × T → T) (hu x)⟩

/-- Lift coordinates on the base by a continuously varying family of line isomorphisms. -/
def lift_stack_coordinates (e : X ≃ₜ F × T) (f : X → ℝ ≃o ℝ)
    (cf : Continuous (fun z : X × ℝ => f z.1 z.2))
    (cg : Continuous (fun z : X × ℝ => (f z.1).symm z.2)) :
    X × ℝ ≃ₜ (F × ℝ) × T where
  toFun z := (((e z.1).1, f z.1 z.2), (e z.1).2)
  invFun z := (e.symm (z.1.1, z.2), (f (e.symm (z.1.1, z.2))).symm z.1.2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  continuous_toFun := ((e.continuous.comp continuous_fst).fst.prodMk cf).prodMk
    (e.continuous.comp continuous_fst).snd
  continuous_invFun := by
    have c : Continuous (fun z : (F × ℝ) × T => e.symm (z.1.1, z.2)) := by fun_prop
    exact c.prodMk (cg.comp (c.prodMk continuous_fst.snd))

variable {n k : ℕ} {C : Set (Fin n → ℝ)} {θ : Fin k → C → ℝ}

/-- Matching all section values preserves membership in each ambient
Tau Ceti cell, including both exterior sectors and the empty stack. -/
theorem stack_cell_transport {x y : C} (f : ℝ ≃o ℝ)
    (hf : ∀ i, f (θ i x) = θ i y) (t : ℝ)
    {D : Set (Fin (n + 1) → ℝ)} (hd : D ∈ stackCells C θ) :
    cylinder C (x, t) ∈ D ↔ cylinder C (y, f t) ∈ D := by
  have hi (S : Set (C × ℝ)) (z : C × ℝ) : cylinder C z ∈ cylinder C '' S ↔ z ∈ S :=
    ⟨fun ⟨w, hw, he⟩ => (cylinder_injective he : w = z) ▸ hw, fun h => ⟨z, h, rfl⟩⟩
  rcases mem_stackCells.mp hd with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [hi, hi, mem_sectionSet, mem_sectionSet]
    change θ i x = t ↔ θ i y = f t
    rw [← hf, f.injective.eq_iff]
  · rw [hi, hi, mem_sectorSet, mem_sectorSet]
    simp only [← hf, f.lt_iff_lt]

/-- Trivialize an arbitrary selection of cells simultaneously above a base
product. Repeated sections are allowed along the boundary, provided their
coincidences are constant in the parameter. -/
theorem stack_union_product (e : C ≃ₜ F × T) (t₀ : T)
    (ct : ∀ i, Continuous (θ i)) (mt : ∀ x, Monotone fun i => θ i x)
    (same : ∀ x y : C, (e x).1 = (e y).1 → ∀ i j, θ i x = θ j x ↔ θ i y = θ j y)
    (L : Set (Set (Fin (n + 1) → ℝ))) (hl : L ⊆ stackCells C θ) :
    ∃ A : Set (F × ℝ), ∃ u : (cylinder C ⁻¹' ⋃₀ L) ≃ₜ A × T,
      ∀ x, (u x).2 = (e x.val.1).2 := by
  let r : C → C := fun x => e.symm ((e x).1, t₀)
  have cr : Continuous r := by unfold r; fun_prop
  have hr (x : C) : (e x).1 = (e (r x)).1 := by simp [r]
  obtain ⟨f, cf, cg, hf⟩ := ordered_stack_transport θ (fun i x => θ i (r x))
    ct (fun i => (ct i).comp cr) mt (fun x => mt (r x)) (fun x => same x _ (hr x))
  let A : Set (F × ℝ) := {z | cylinder C (e.symm (z.1, t₀), z.2) ∈ ⋃₀ L}
  refine ⟨A, restrict_product_coordinates (lift_stack_coordinates e f cf cg) _ A ?_⟩
  rintro ⟨x, t⟩
  change cylinder C (x, t) ∈ ⋃₀ L ↔ cylinder C (r x, f x t) ∈ ⋃₀ L
  constructor
  · rintro ⟨D, hd, hx⟩
    exact ⟨D, hd, (stack_cell_transport (x := x) (y := r x) (f x) (hf x) t (hl hd)).mp hx⟩
  · rintro ⟨D, hd, hx⟩
    exact ⟨D, hd, (stack_cell_transport (x := x) (y := r x) (f x) (hf x) t (hl hd)).mpr hx⟩

/-- In a Tau Ceti semialgebraic stack the strict order supplies the
coincidence condition automatically. -/
theorem semialgebraic_stack_product (e : C ≃ₜ F × T) (t₀ : T)
    (hθ : IsSemialgebraicStack C θ)
    (L : Set (Set (Fin (n + 1) → ℝ))) (hl : L ⊆ stackCells C θ) :
    ∃ A : Set (F × ℝ), ∃ u : (cylinder C ⁻¹' ⋃₀ L) ≃ₜ A × T,
      ∀ x, (u x).2 = (e x.val.1).2 := by
  apply stack_union_product e t₀ hθ.continuous (fun x => (hθ.strictMono x).monotone) _ L hl
  intro x y _ i j
  exact (hθ.strictMono x).injective.eq_iff.trans (hθ.strictMono y).injective.eq_iff.symm

end KingDimcaExperiment

#print axioms KingDimcaExperiment.restrict_product_coordinates
#print axioms KingDimcaExperiment.lift_stack_coordinates
#print axioms KingDimcaExperiment.stack_cell_transport
#print axioms KingDimcaExperiment.stack_union_product
#print axioms KingDimcaExperiment.semialgebraic_stack_product

#print axioms KingDimcaExperiment.restrict_product_coordinates_full
