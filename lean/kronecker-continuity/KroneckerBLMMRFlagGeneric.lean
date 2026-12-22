import KroneckerBLMMRFlagAvoid
import KroneckerBLMMRFlagForms
import KroneckerBLMMRFlagExtreme

/-!
# Existence of decreasing rational weights with simple walls

Avoid the zero sets of every nontrivial mean difference and every
nontrivial difference of crossing times. The latter are linear forms
on the weights once the two supports are fixed.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

private theorem gap_single (i j : Label) (w : Label → ℚ) :
    gapForm {i} {j} w = w i - w j := by
  simp [gapForm_apply, mean]

private theorem tied_time_eq {L S T : Finset Label} {w : Label → ℚ} {c : ℚ}
    (h : Tied L w c S T) (hr : rate S < rate T) :
    timeForm S T w = c := by
  rw [timeForm_apply, div_eq_iff (sub_pos.mpr hr).ne']
  have he := h.2.2.2
  unfold slope at he
  linarith

theorem generic_exists (L : Finset Label) :
    ∃ w, Decreasing L w ∧ Generic L w := by
  classical
  let pairs := family L ×ˢ family L
  let gaps := pairs.image (fun p => gapForm p.1 p.2)
  let diff := (pairs ×ˢ pairs).image (fun p =>
    timeForm p.1.1 p.1.2 - timeForm p.2.1 p.2.2)
  let D := (gaps ∪ diff).filter (fun f => ∃ v, f v ≠ 0)
  let increasing := (L ×ˢ L).filter (fun p => p.1.1 = p.2.1 ∧ p.1.2 < p.2.2)
  let P := increasing.image (fun p => gapForm {p.1} {p.2})
  let v₀ := fun i : Label => -(i.2 : ℚ)
  have hP : ∀ f ∈ P, 0 < f v₀ := by
    intro f hf
    obtain ⟨⟨i,j⟩, hp, rfl⟩ := Finset.mem_image.mp hf
    change 0 < gapForm {i} {j} v₀
    have hlt : (i.2 : ℚ) < j.2 := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
    rw [gap_single, sub_pos]
    exact neg_lt_neg hlt
  obtain ⟨w, avoid, pos⟩ := avoid_finite D (fun _ h => (Finset.mem_filter.mp h).2) P v₀ hP
  have ht {c : ℚ} {S T : Finset Label} (h : Tied L w c S T) :
      rate S ≠ rate T := by
    have hm : gapForm S T ∈ gaps :=
      Finset.mem_image.mpr ⟨(S,T),Finset.mem_product.mpr ⟨h.1,h.2.1⟩,rfl⟩
    have hg := avoid _ (Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (.inl hm),
      gap_nonzero (mem_family.mp h.1).2 h.2.2.1⟩)
    intro he
    apply hg
    rw [gapForm_apply, sub_eq_zero]
    have hh := h.2.2.2
    unfold slope at hh
    rw [he] at hh
    exact add_right_cancel hh
  have same {c : ℚ} {S T A B : Finset Label}
      (h : Tied L w c S T) (k : Tied L w c A B)
      (hr : rate S < rate T) (hr' : rate A < rate B) :
      A = S ∧ B = T := by
    have he : (S,T) = (A,B) := by
      by_contra hn
      have hm : timeForm S T - timeForm A B ∈ diff :=
        Finset.mem_image.mpr ⟨((S,T),(A,B)),Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨h.1,h.2.1⟩,Finset.mem_product.mpr ⟨k.1,k.2.1⟩⟩,rfl⟩
      apply avoid _ (Finset.mem_filter.mpr ⟨Finset.mem_union.mpr (.inr hm),
        time_ne h.2.2.1 k.2.2.1 hr hr' hn⟩)
      rw [LinearMap.sub_apply, tied_time_eq h hr, tied_time_eq k hr', sub_self]
    exact Prod.mk.inj he.symm
  refine ⟨w, ?_, fun {_ _ _} h => ht h, ?_⟩
  · intro i hi j hj htype hij
    have hp : gapForm {i} {j} ∈ P :=
      Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hi,hj⟩,htype,hij⟩,rfl⟩
    simpa only [gap_single, sub_pos] using pos _ hp
  · intro c S T A B h k
    rcases lt_or_gt_of_ne (ht h) with hr | hr <;>
      rcases lt_or_gt_of_ne (ht k) with hr' | hr'
    · exact .inl (same h k hr hr')
    · exact .inr (same h k.flip hr hr').symm
    · exact .inr (same h.flip k hr hr')
    · exact .inl (same h.flip k.flip hr hr').symm

end BLMMRPrimitive.Flags
