import KingWalterNormalEquivalence
import KingWalterNormalChart

/-! In the normal form the difference map on the complement of the diagonal
and its restriction to a transverse slice are both homotopy equivalences. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace KingWalterExperiment
open KroneckerScopedModuli
open scoped ContinuousMap

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

theorem difference_equiv (B : Set E) (hb : Convex ℝ B) (ho : IsOpen B) (hz : (0 : E) ∈ B) :
    ∃ e : OffDiagonal B ≃ₕ nonzeroVectors E,
      ∀ z : OffDiagonal B, (e z).val = z.val.1.val - z.val.2.val := by
  let L := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
  let R := (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)
  have hr (x : E) : L (R x) = x := sub_zero x
  let C := B ×ˢ B
  obtain ⟨e,he⟩ := normal_equiv C (hb.prod hb) (ho.prod ho) ⟨hz,hz⟩ L R hr
  let T := normalComplement C L
  let a := Homeomorph.Set.prod B B
  have h (p : C) : p.val ∈ T ↔ (a p).1 ≠ (a p).2 := by
    change p.val ∈ C ∧ p.val.1 - p.val.2 ≠ 0 ↔ _
    rw [and_iff_right p.property, sub_ne_zero]
    exact not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let u : (Subtype.val ⁻¹' T : Set C) ≃ₜ OffDiagonal B := a.subtype h
  let v := KingDimcaExperiment.subsetPreimageHomeomorph C T Set.inter_subset_left
  let g := u.symm.trans v
  exact ⟨g.toHomotopyEquiv.trans e, fun z => he (g z)⟩

abbrev Deleted (x : X) := {z : X // z ≠ x}

theorem difference_chart (B : Set E) (hb : Convex ℝ B) (ho : IsOpen B) (hz : (0 : E) ∈ B)
    (a : X ≃ₜ B) (p : X) (hp : (a p).val = 0) :
    ∃ (e : OffDiagonal X ≃ₕ nonzeroVectors E) (f : Deleted p ≃ₕ nonzeroVectors E),
      (∀ z : OffDiagonal X, (e z).val = (a z.val.1).val - (a z.val.2).val) ∧
      (∀ x : Deleted p, (f x).val = (a x.val).val) ∧
      ∀ x : Deleted p, e ⟨(x.val,p),x.property⟩ = f x := by
  obtain ⟨e,he⟩ := difference_equiv B hb ho hz
  let L := ContinuousLinearMap.id ℝ E
  obtain ⟨f,hf⟩ := normal_equiv B hb ho hz L L (fun _ => rfl)
  let T := normalComplement B L
  have h (x : X) : x ≠ p ↔ (a x).val ∈ T := by
    change x ≠ p ↔ (a x).val ∈ B ∧ (a x).val ≠ 0
    rw [and_iff_right (a x).property, ← hp]
    exact not_congr ⟨fun he => congrArg (fun y => (a y).val) he, fun he => a.injective (Subtype.ext he)⟩
  let u : Deleted p ≃ₜ (Subtype.val ⁻¹' T : Set B) := a.subtype h
  let g := u.trans (KingDimcaExperiment.subsetPreimageHomeomorph B T Set.inter_subset_left)
  let e' := (offDiagonalHomeo a).toHomotopyEquiv.trans e
  let f' := g.toHomotopyEquiv.trans f
  have he' (z : OffDiagonal X) : (e' z).val = (a z.val.1).val - (a z.val.2).val :=
    he (offDiagonalHomeo a z)
  have hf' (x : Deleted p) : (f' x).val = (a x.val).val := hf (g x)
  refine ⟨e',f',he',hf',fun x => ?_⟩
  apply Subtype.ext
  rw [he',hf']
  change (a x.val).val - (a p).val = _
  rw [hp,sub_zero]

end KingWalterExperiment
