import StackProduct
import TauCeti.Geometry.RealAlgebraic.CAD.Existence

/-! Section 2.1. Product coordinates for semialgebraic projections via the
cylindrical algebraic decomposition theorem in TauCeti.Geometry.RealAlgebraic.CAD.Existence. -/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti

variable {n : ℕ} {C : Set (Fin n → ℝ)} {S : Set (Fin (n + 1) → ℝ)}

/-- The cylinder chart on the part of S over C. -/
def cylinderChart (C : Set (Fin n → ℝ)) (S : Set (Fin (n + 1) → ℝ)) :
    (S ∩ Fin.tail ⁻¹' C : Set (Fin (n + 1) → ℝ)) ≃ₜ (cylinder C ⁻¹' S) where
  toFun z := ⟨(⟨Fin.tail z.val, z.property.2⟩, z.val 0), by
    change Fin.cons (z.val 0) (Fin.tail z.val) ∈ S
    rw [Fin.cons_self_tail]
    exact z.property.1⟩
  invFun z := ⟨cylinder C z.val, z.property, z.val.1.property⟩
  left_inv z := Subtype.ext (Fin.cons_self_tail z.val)
  right_inv _ := rfl
  continuous_toFun := by
    have ct : Continuous (fun z : (S ∩ Fin.tail ⁻¹' C : Set (Fin (n + 1) → ℝ)) =>
        Fin.tail z.val) := continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtypeVal
    exact ((ct.subtype_mk _).prodMk ((continuous_apply 0).comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun := (continuous_cylinder.comp continuous_subtypeVal).subtype_mk _

/-- Over each base cell the entire selected subset is a product, with
the same change of coordinates on all its incident sections and sectors. -/
theorem cad_projection_product (hs : IsSemialgebraic S) :
    ∃ D, IsCAD n D ∧ ∀ C ∈ D, ∃ A : Set (Unit × ℝ),
      ∃ u : (S ∩ Fin.tail ⁻¹' C : Set (Fin (n + 1) → ℝ)) ≃ₜ A × C,
        ∀ z, (u z).2.val = Fin.tail z.val := by
  obtain ⟨D, hd, hsub⟩ := hs.exists_isCAD_subset_or_disjoint
  cases hd with
  | succ k θ hb hθ =>
    refine ⟨_, hb, ?_⟩
    intro C hc
    let L := {E ∈ stackCells C (θ C) | E ⊆ S}
    have eq : cylinder C ⁻¹' ⋃₀ L = cylinder C ⁻¹' S := by
      ext z
      constructor
      · rintro ⟨E, he, hz⟩
        exact he.2 hz
      · intro hz
        have hm : cylinder C z ∈ ⋃₀ stackCells C (θ C) := by
          rw [sUnion_stackCells (fun x => ((hθ C hc).strictMono x).monotone)]
          exact z.1.property
        obtain ⟨E, he, hy⟩ := mem_sUnion.mp hm
        have h := hsub E (mem_iUnion₂.mpr ⟨C, hc, he⟩)
        exact ⟨E, ⟨he, h.resolve_right fun d => disjoint_left.mp d hy hz⟩, hy⟩
    obtain ⟨x, hx⟩ := (hb.isConnected hc).nonempty
    let e : C ≃ₜ Unit × C :=
      { toFun := fun y => ((), y)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_const.prodMk continuous_id
        continuous_invFun := continuous_snd }
    have h := semialgebraic_stack_product e ⟨x, hx⟩ (hθ C hc) L (fun _ he => he.1)
    rw [eq] at h
    obtain ⟨A, u, hu⟩ := h
    exact ⟨A, (cylinderChart C S).trans u, fun z =>
      congrArg Subtype.val (hu (cylinderChart C S z))⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.cylinderChart
#print axioms KingDimcaExperiment.cad_projection_product
