import KroneckerBLMMRFlagLines
import KingWalterCharts

/-!
# Representatives of lines with a fixed nonzero coordinate

Number a finite set of coordinates once. The affine charts for the
scalar quotient then give local sections on which one prescribed
coordinate is identically one.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower
open KingWalterExperiment

variable {α : Type} [Fintype α]

private def lineCoords (α : Type) [Fintype α] :
    {v : α → ℂ // v ≠ 0} ≃ₜ Punctured (Fintype.card α) :=
  let e := Fintype.equivFin α
  let p : (α → ℂ) ≃ₜ (Fin (Fintype.card α) → ℂ) :=
    { toFun := fun v i => v (e.symm i)
      invFun := fun w j => w (e j)
      left_inv := by
        intro v
        funext j
        exact congrArg v (e.symm_apply_apply j)
      right_inv := by
        intro w
        funext i
        exact congrArg w (e.apply_symm_apply i)
      continuous_toFun := continuous_pi fun i => continuous_apply (e.symm i)
      continuous_invFun := continuous_pi fun j => continuous_apply (e j) }
  p.subtype (p := fun v => v ≠ 0) (q := fun w => w ≠ 0) (by
    intro v
    have h0 : p 0 = 0 := rfl
    constructor
    · exact fun hv h => hv (p.injective (h.trans h0.symm))
    · exact fun hv h => hv ((congrArg p h).trans h0))

def lineOf (v : {v : α → ℂ // v ≠ 0}) : lines (Fintype.card α) :=
  toLines (Fintype.card α) (lineCoords α v)

theorem lineOf_quotient (α : Type) [Fintype α] :
    Topology.IsQuotientMap (lineOf (α := α)) :=
  (toLines_quotient (Fintype.card α)).comp (lineCoords α).isQuotientMap

theorem continuous_lineOf (α : Type) [Fintype α] :
    Continuous (lineOf (α := α)) :=
  (lineOf_quotient α).continuous

theorem lineOf_eq (v w : {v : α → ℂ // v ≠ 0}) :
    lineOf v = lineOf w ↔ ∃ c : ℂ, c ≠ 0 ∧ v.val = c • w.val := by
  unfold lineOf
  rw [toLines_eq]
  let e := Fintype.equivFin α
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    funext j
    have hj := congrFun h (e j)
    change v.val (e.symm (e j)) = c • w.val (e.symm (e j)) at hj
    rw [e.symm_apply_apply] at hj
    exact hj
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,funext fun i => congrFun h (e.symm i)⟩

private theorem line_scalars (n : ℕ) : scalarFibers (toLines n) := by
  intro v w
  rw [eq_comm, toLines_eq]
  constructor
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun i => congrFun h i⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,funext h⟩

theorem lineOf_sections (α : Type) [Fintype α] (l : lines (Fintype.card α)) :
    ∃ (O : Set (lines (Fintype.card α))) (j : α), IsOpen O ∧ l ∈ O ∧
      ∃ v : O → {v : α → ℂ // v ≠ 0}, Continuous v ∧
        (∀ y, (v y).val j ≠ 0) ∧ ∀ y, lineOf (v y) = y.val := by
  let n := Fintype.card α
  let e := Fintype.equivFin α
  have hq := toLines_quotient n
  have hf := line_scalars n
  obtain ⟨z,hz⟩ := hq.surjective l
  obtain ⟨i,hi⟩ : ∃ i, z.val i ≠ 0 := by
    by_contra! h
    exact z.property (funext h)
  let d := affineChart hq hf i
  let g : chart (toLines n) i → Punctured n := ofSlice i ∘ d.symm
  have cg : Continuous g :=
    (show Continuous (ofSlice i) from continuous_subtypeVal.subtype_mk _).comp d.symm.continuous
  refine ⟨chart (toLines n) i,e.symm i,chart_open hq hf i,⟨z,hz,hi⟩,
    (lineCoords α).symm ∘ g,(lineCoords α).symm.continuous.comp cg,?_,?_⟩
  · intro y
    change (g y).val (e (e.symm i)) ≠ 0
    rw [e.apply_symm_apply]
    exact ne_of_eq_of_ne (show (g y).val i = 1 from (d.symm y).property) one_ne_zero
  · intro y
    change toLines n (lineCoords α ((lineCoords α).symm (g y))) = y.val
    rw [Homeomorph.apply_symm_apply]
    exact congrArg Subtype.val (d.apply_symm_apply y)

end BLMMRPrimitive.Flags.Tower
end
