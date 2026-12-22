import KingDimcaProof

/-! A single norm cutoff for the full closed model and its closed fixed
set. The King–Dimca product on a ray simultaneously respects both sets. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TorusLocalization
open KingDimcaExperiment TauCeti Set Metric
variable {J : Type} [Fintype J]

theorem common_core (S : Bool → Set (J → ℝ)) (hs : ∀ i, IsSemialgebraic (S i)) :
    ∃ b : ℝ, ∀ i, Nonempty (ContinuousMap.HomotopyEquiv ↥(S i)
      ↥(S i ∩ closedBall 0 b : Set (J → ℝ))) := by
  let e := Fintype.equivFin J
  let G := fun i => normLift '' ((fun x => x ∘ e) ⁻¹' S i)
  have hg (i) : IsSemialgebraic (G i) := normLift_semialgebraic ((hs i).preimage_comp e)
  obtain ⟨b,_,F,tF,u,ht,same⟩ := simultaneous_ray (Fintype.card J) Bool G hg 0
  refine ⟨b,fun i => ?_⟩
  let A := {z : F | (u.symm (z, ⟨b, Set.mem_Ici.mpr le_rfl⟩)).val ∈ G i}
  have h (x : upperRegion (Fintype.card J) b) : x.val ∈ G i ↔ (u x).1 ∈ A :=
    same x (u.symm ((u x).1, ⟨b, Set.mem_Ici.mpr le_rfl⟩)) (by rw [u.apply_symm_apply]) i
  obtain ⟨v,hv⟩ := restrict_product_coordinates u {x | x.val ∈ G i} A h
  let j := normEndGraph e (S i) b
  let H : C(↥(S i), ℝ) := ⟨fun x => ‖x.val‖,continuous_subtypeVal.norm⟩
  have hh (x : {x : S i // b ≤ H x}) : ((j.trans v) x).2.val = H x.val := by
    refine (congrArg Subtype.val (hv (j x))).trans ((ht (j x).val).trans ?_)
    change normLift (x.val.val ∘ e.symm) (Fin.last _) = ‖x.val.val‖
    rw [normLift,Fin.snoc_last,norm_enum]
  obtain ⟨c,hom,bd,fix⟩ := compress_product_end H b (j.trans v) hh
  let T := S i ∩ closedBall (0 : J → ℝ) b
  let f : C(↥(S i),↥T) := ⟨fun x => ⟨(c x).val,(c x).property,mem_closedBall.mpr
    (by rw [dist_zero_right]; exact bd x)⟩,(continuous_subtypeVal.comp c.continuous).subtype_mk _⟩
  let g : C(↥T,↥(S i)) := ⟨fun x => ⟨x.val,x.property.1⟩,continuous_subtypeVal.subtype_mk _⟩
  refine ⟨⟨f,g,hom,?_⟩⟩
  have eq : f.comp g = ContinuousMap.id _ := by
    apply ContinuousMap.ext
    intro x
    have hx := mem_closedBall.mp x.property.2
    rw [dist_zero_right] at hx
    exact Subtype.ext (congrArg (fun z : S i => z.val) (fix (g x) hx))
  rw [eq]

end TorusLocalization
