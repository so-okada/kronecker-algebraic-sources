import KingWalterDiagonalMoves
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Ring

/-! A supported interpolation in one convex chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open scoped unitInterval Topology
variable {X : Type} [TopologicalSpace X]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U A : Set X} {B : Set E}

theorem moves_chart (hu : IsOpen U) (hb : Convex ℝ B) (e : U ≃ₜ B)
    (w : C(X,ℝ)) (hw : tsupport w ⊆ U) (hw1 : ∀ x, w x ∈ Set.Icc 0 1)
    (hwa : ∀ x ∈ A, w x = 1) : Moves A := by
  classical
  let W := U ×ˢ U
  let V := W ∪ ((tsupport w)ᶜ ×ˢ (Set.univ : Set X))
  have ho : IsOpen W := hu.prod hu
  have hv : IsOpen V := ho.union (isClosed_closure.isOpen_compl.prod isOpen_univ)
  have hd (x : X) : (x,x) ∈ V := by
    by_cases hx : x ∈ tsupport w
    · exact Or.inl ⟨hw hx,hw hx⟩
    · exact Or.inr ⟨hx,Set.mem_univ _⟩
  let a : I × W → ℝ := fun p => p.1.val * w p.2.val.1
  have ha : Continuous a := (continuous_subtypeVal.comp continuous_fst).mul
    (w.continuous.comp (continuous_subtypeVal.fst.comp continuous_snd))
  let l : I × W → B := fun p => e ⟨p.2.val.1,p.2.property.1⟩
  let r : I × W → B := fun p => e ⟨p.2.val.2,p.2.property.2⟩
  have hl : Continuous l := e.continuous.comp
    ((continuous_subtypeVal.fst.comp continuous_snd).subtype_mk _)
  have hr : Continuous r := e.continuous.comp
    ((continuous_subtypeVal.snd.comp continuous_snd).subtype_mk _)
  have hmem (p : I × W) : a p • (l p).val + (1-a p) • (r p).val ∈ B := by
    have h0 : 0 ≤ a p := mul_nonneg p.1.property.1 (hw1 _).1
    have h1 : a p ≤ 1 := (mul_le_of_le_one_right p.1.property.1 (hw1 _).2).trans p.1.property.2
    exact hb (l p).property (r p).property h0 (sub_nonneg.mpr h1) (by ring)
  let F : I × W → X := fun p => (e.symm ⟨_,hmem p⟩).val
  have hF : Continuous F := continuous_subtypeVal.comp (e.symm.continuous.comp
    (((ha.smul (continuous_subtypeVal.comp hl)).add
      ((continuous_const.sub ha).smul (continuous_subtypeVal.comp hr))).subtype_mk _))
  have h0 (p : I × W) (h : a p = 0) : F p = p.2.val.2 := by
    have he : (⟨_,hmem p⟩ : B) = r p := Subtype.ext (by simp [h])
    unfold F
    rw [he]
    exact congrArg Subtype.val (e.symm_apply_apply _)
  have h1 (p : I × W) (h : a p = 1 ∨ p.2.val.1 = p.2.val.2) : F p = p.2.val.1 := by
    have he : (⟨_,hmem p⟩ : B) = l p := by
      apply Subtype.ext
      change a p • (l p).val + (1-a p) • (r p).val = (l p).val
      rcases h with h | h
      · simp [h]
      · rw [show r p = l p from congrArg e (Subtype.ext h.symm), ← add_smul]
        simp
    unfold F
    rw [he]
    exact congrArg Subtype.val (e.symm_apply_apply _)
  let H (p : I × V) := if h : p.2.val ∈ W then F (p.1,⟨p.2.val,h⟩) else p.2.val.2
  have hH : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hc : Continuous (fun q : I × V => q.2.val) := continuous_subtypeVal.comp continuous_snd
    by_cases h : p.2.val ∈ W
    · let S : Set (I × V) := {q | q.2.val ∈ W}
      have hs : IsOpen S := ho.preimage hc
      have ht : ContinuousOn H S := by
        rw [continuousOn_iff_continuous_domRestrict]
        let g : S → I × W := fun q => (q.val.1,⟨q.val.2.val,q.property⟩)
        have hg : Continuous g := continuous_subtypeVal.fst.prodMk
          ((hc.comp continuous_subtypeVal).subtype_mk _)
        apply (hF.comp hg).congr
        intro q
        change F (g q) = H q.val
        unfold H
        exact (show H q.val = F (g q) from by
          unfold H
          exact dite_eq_left (show q.val.2.val ∈ W from q.property)).symm
      exact ht.continuousAt (hs.mem_nhds h)
    · have hh : p.2.val.1 ∉ tsupport w := (p.2.property.resolve_left h).1
      have hz := (notMem_tsupport_iff_eventuallyEq.mp hh).comp_tendsto (hc.fst.continuousAt (x := p))
      apply hc.snd.continuousAt.congr
      filter_upwards [hz] with q hq
      change w q.2.val.1 = 0 at hq
      unfold H
      split
      · rename_i hq'
        exact (h0 (q.1,⟨q.2.val,hq'⟩) (by simp [a,hq])).symm
      · rfl
  refine ⟨V,hv,hd,⟨fun p => H (1,p),hH.comp (continuous_const.prodMk continuous_id)⟩,?_,?_⟩
  · refine ⟨{ toFun := H, continuous_toFun := hH, map_zero_left := ?_, map_one_left := fun _ => rfl }⟩
    intro p
    unfold H
    split
    · exact h0 _ (by simp [a])
    · rfl
  · intro p hp
    change H (1,p) = _
    unfold H
    split
    · apply h1
      rcases hp with he | ha'
      · exact Or.inr he
      · exact Or.inl (by simp [a,hwa _ ha'])
    · rename_i hn
      rcases hp with he | ha'
      · exact he.symm
      · have hzero := image_eq_zero_of_notMem_tsupport (show p.val.1 ∉ tsupport w from
          (p.property.resolve_left hn).1)
        exact (one_ne_zero ((hwa _ ha').symm.trans hzero)).elim

end KingWalterExperiment
