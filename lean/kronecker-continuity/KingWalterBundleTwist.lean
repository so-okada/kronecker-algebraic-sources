import KingWalterProjectionBundle
import KingWalterTwistedFrame

/-! A complex vector bundle on the extended base times projective space.
Its model consists of an arrow fiber and the stabilizing complement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace KingWalterExperiment
open Module

variable {Z H K V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

abbrev StableModel (V W H : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup H] [NormedSpace ℂ H] :=
  W × (Fin (finrank ℂ H - finrank ℂ V) → ℂ)

theorem uniform_fixed {S : Z → K →ₗ[ℂ] K} (hs : uniformImage W S) (z : Z) :
    ∃ k : W →ₗ[ℂ] K, fixedFrame (S z) k := by
  obtain ⟨k,s,hl,hr⟩ := hs z
  refine ⟨k,Function.LeftInverse.injective (show Function.LeftInverse s k from hl),?_⟩
  intro w
  constructor
  · exact fun h => ⟨s w,(hr w).trans h⟩
  · rintro ⟨v,rfl⟩
    rw [← hr,hl]

theorem uniform_null [FiniteDimensional ℂ H] [FiniteDimensional ℂ V]
    {R : Z → H →ₗ[ℂ] H} (hr : uniformImage V R) (z : Z) :
    ∃ l : (Fin (finrank ℂ H - finrank ℂ V) → ℂ) →ₗ[ℂ] H, nullFrame (R z) l := by
  obtain ⟨j,r,hl,hj⟩ := hr z
  have he : j.comp r = R z := LinearMap.ext hj
  have hdim := (splitCoordinates j r hl).finrank_eq
  rw [he,finrank_prod] at hdim
  let C := Fin (finrank ℂ H - finrank ℂ V) → ℂ
  have hc : finrank ℂ C = finrank ℂ (LinearMap.ker (R z)) := by
    unfold C
    rw [finrank_fin_fun]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hc
  refine ⟨(LinearMap.ker (R z)).subtype.comp e.toLinearMap,
    Subtype.val_injective.comp e.injective,?_⟩
  intro w
  constructor
  · intro hw
    exact ⟨e.symm ⟨w,hw⟩,congrArg Subtype.val (e.apply_symm_apply ⟨w,hw⟩)⟩
  · rintro ⟨v,rfl⟩
    exact (e v).property

variable [FiniteDimensional ℂ H] [FiniteDimensional ℂ V]
    {R : Z → H →ₗ[ℂ] H} {S : Z → K →ₗ[ℂ] K}

theorem extended_target_frames (hr : uniformImage V R) (hs : uniformImage W S)
    (p : Z × Projectivization ℂ H) :
    ∃ a : StableModel V W H →ₗ[ℂ] (H →L[ℂ] K × H),
      fixedFrame (lineTwist (sumProjection R S) p) a := by
  obtain ⟨k,hk⟩ := uniform_fixed hs p.1
  obtain ⟨l,hl⟩ := uniform_null hr p.1
  have h := twistedFrame_fixed (target_frame p.1 hk hl) p.2.rep_ne_zero
  rw [p.2.mk_rep] at h
  exact ⟨_,h⟩

theorem extended_target_bundle [TopologicalSpace Z] [FiniteDimensional ℂ K]
    [FiniteDimensional ℂ W] (hp : projectionFamily R) (hq : projectionFamily S)
    (hr : uniformImage V R) (hs : uniformImage W S) :
    let B := Z × Projectivization ℂ H
    let E := StableModel V W H
    ∃ A : VectorBundleCore ℂ B E B,
    ∃ J : B → E →ₗ[ℂ] (H →L[ℂ] K × H),
    ∃ L : B → (H →L[ℂ] K × H) →ₗ[ℂ] E,
      realizesCore id A (lineTwist (sumProjection R S)) J L :=
  projection_bundle _ (lineTwist_family _ (sumProjection_family hp hq))
    (extended_target_frames hr hs)

end KingWalterExperiment
