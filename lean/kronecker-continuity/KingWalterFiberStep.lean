import KingWalterFiberOverlap
import KingWalterMVNatural

/-! Suspension induction for detection on a product with an arbitrary
base. The connecting map commutes with including each individual fiber. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable {F : Type} [TopologicalSpace F] (U V : Set F) [ContractibleSpace U]
  [ContractibleSpace V] (ho : IsOpen U) (hv : IsOpen V)
  (hc : ∀ y : F, y ∈ U ∨ y ∈ V)

include ho hv hc in
theorem suspension_detection (hi : (U ∩ V : Set F).Nonempty) (n : ℕ)
    (hd : fiberDetection (U ∩ V : Set F) n) : fiberDetection F (n+1) := by
  intro X p a hp ha
  obtain ⟨q,hq⟩ := hi
  have hq' (z) : a (inducedQ (atLevel X q) (n+1) z) = 0 := by
    rcases hc p with h | h
    · rw [change_level X U hq.1 h,hp]
    · rw [change_level X V hq.2 h,hp]
  let Y := TopCat.of (X × F)
  let S := overSide X U
  let T := overSide X V
  have hs : IsOpen S := ho.preimage continuous_snd
  have ht : IsOpen T := hv.preimage continuous_snd
  have hu (z : Y) : z ∈ S ∨ z ∈ T := hc z.2
  have hl (z) : a (inducedQ (inclusionQ Y S) (n+1) z) = 0 := by
    rw [side_contraction X U q hq.1,← inducedQ_comp,hq']
  have hr (z) : a (inducedQ (inclusionQ Y T) (n+1) z) = 0 := by
    rw [side_contraction X V q hq.2,← inducedQ_comp,hq']
  obtain ⟨b,hb⟩ := factor_connecting Y S T hs ht hu n a hl hr
  let I := (U ∩ V : Set F)
  let c := b.comp (inducedQ (zipOverlap X U V) n)
  have hred (x : X) (w : Homology (TopCat.of I) n)
      (hw : inducedQ (toPoint (TopCat.of I)) n w = 0) :
      c (inducedQ (atFiber X I x) n w) = 0 := by
    let f := atFiber X F x
    have h : Set.MapsTo f U S := fun _ h => h
    have k : Set.MapsTo f V T := fun _ h => h
    have h₁ := contractible_image_zero (overlapLeft (TopCat.of F) U V) n w hw
    have h₂ := contractible_image_zero (overlapRight (TopCat.of F) U V) n w hw
    obtain ⟨z,rfl⟩ := (boundary_range (TopCat.of F) U V ho hv hc n w).mpr ⟨h₁,h₂⟩
    unfold c
    rw [LinearMap.comp_apply,inducedQ_comp,
      show atFiber X I x ≫ zipOverlap X U V = restrictQ f (h.inter_inter k) from rfl,
      mv_naturality f h k ho hv hc hs ht hu,hb]
    exact ha x z
  apply LinearMap.ext
  intro z
  have hz := fiber_kernel hd X (⟨q,hq⟩ : I) c hred _
    (overlap_boundary_zero X U V hs ht hu n z)
  unfold c at hz
  rw [LinearMap.comp_apply,inducedQ_comp,show unzipOverlap X U V ≫ zipOverlap X U V =
    𝟙 (TopCat.of (S ∩ T : Set Y)) from rfl,inducedQ_id,hb] at hz
  exact hz

theorem union_detection (hU : IsOpen U) (hV : IsOpen V)
    (hi : (U ∩ V : Set F).Nonempty) (n : ℕ) (hd : fiberDetection (U ∩ V : Set F) n) :
    fiberDetection (U ∪ V : Set F) (n+1) := by
  let B := (U ∪ V : Set F)
  let L : Set B := Subtype.val ⁻¹' U
  let R : Set B := Subtype.val ⁻¹' V
  let : ContractibleSpace L :=
    (subsetPreimageHomeomorph B U Set.subset_union_left).contractibleSpace_iff.mpr inferInstance
  let : ContractibleSpace R :=
    (subsetPreimageHomeomorph B V Set.subset_union_right).contractibleSpace_iff.mpr inferInstance
  obtain ⟨q,hq⟩ := hi
  exact suspension_detection L R (hU.preimage continuous_subtypeVal)
    (hV.preimage continuous_subtypeVal) (fun x => x.property)
    ⟨⟨q,Or.inl hq.1⟩,hq⟩ n (fiberDetection_homeo
      (subsetPreimageHomeomorph B (U ∩ V) (Set.inter_subset_left.trans Set.subset_union_left)) hd)

end KingWalterExperiment
