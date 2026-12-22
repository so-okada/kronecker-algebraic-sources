import KingWalterProjectiveIncidence

/-! Moving projective coordinates over the base. The product quotient is open,
so a continuous family of frame changes descends jointly in the two variables. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace KingWalterExperiment
open Topology

variable {X H V K : Type} [TopologicalSpace X]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

theorem frame_vector_ne (a : H ≃L[ℂ] V) {u : H} (hu : u ≠ 0) : a u ≠ 0 :=
  fun h => hu (a.injective (h.trans (map_zero a).symm))

def projectiveFrame (e : X → H ≃L[ℂ] V) (p : X × Projectivization ℂ H) :
    X × Projectivization ℂ V :=
  (p.1, Projectivization.map (e p.1).toLinearEquiv.toLinearMap (e p.1).injective p.2)

omit [TopologicalSpace X] in
theorem projectiveFrame_mk (e : X → H ≃L[ℂ] V) (x : X) (u : H) (hu : u ≠ 0) :
    projectiveFrame e (x, Projectivization.mk ℂ u hu) =
      (x, Projectivization.mk ℂ (e x u) (frame_vector_ne (e x) hu)) := rfl

omit [TopologicalSpace X] in
theorem projectiveFrame_inverse (e : X → H ≃L[ℂ] V) :
    Function.LeftInverse (projectiveFrame (fun x => (e x).symm)) (projectiveFrame e) := by
  rintro ⟨x,L⟩
  induction L using Projectivization.ind with
  | h u hu =>
    rw [projectiveFrame_mk, projectiveFrame_mk]
    refine Prod.ext rfl ?_
    exact (Projectivization.mk_eq_mk_iff' ℂ ((e x).symm (e x u)) u _ hu).mpr
      ⟨1, by simp⟩

theorem continuous_projectiveFrame (e : X → H ≃L[ℂ] V)
    (he : Continuous fun p : X × H => e p.1 p.2) : Continuous (projectiveFrame e) := by
  have hi : IsOpenQuotientMap (id : X → X) :=
    ⟨Function.surjective_id, continuous_id, (Homeomorph.refl X).isOpenMap⟩
  have hq := hi.prodMap (Projectivization.isOpenQuotientMap_mk'
    (K := ℂ) (V := H))
  apply hq.isQuotientMap.continuous_iff.mpr
  have hc : Continuous fun p : X × {v : H // v ≠ 0} => e p.1 p.2.val :=
    he.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  exact continuous_fst.prodMk (Projectivization.continuous_mk hc
    (fun p => frame_vector_ne (e p.1) p.2.property))

def projectiveFrameHomeo (e : X → H ≃L[ℂ] V)
    (he : Continuous fun p : X × H => e p.1 p.2)
    (hi : Continuous fun p : X × V => (e p.1).symm p.2) :
    (X × Projectivization ℂ H) ≃ₜ (X × Projectivization ℂ V) where
  toFun := projectiveFrame e
  invFun := projectiveFrame (fun x => (e x).symm)
  left_inv := projectiveFrame_inverse e
  right_inv := projectiveFrame_inverse (fun x => (e x).symm)
  continuous_toFun := continuous_projectiveFrame e he
  continuous_invFun := continuous_projectiveFrame _ hi

theorem moving_affine_openEmbedding (e : X → H ≃L[ℂ] ℂ × K)
    (he : Continuous fun p : X × H => e p.1 p.2)
    (hi : Continuous fun p : X × ℂ × K => (e p.1).symm p.2) :
    IsOpenEmbedding (fun p : X × K => (p.1,affineLine (e p.1) p.2)) := by
  have hid : IsOpenEmbedding (id : X → X) := (Homeomorph.refl X).isOpenEmbedding
  exact (projectiveFrameHomeo e he hi).symm.isOpenEmbedding.comp
    (hid.prodMap (affineLine_openEmbedding (ContinuousLinearEquiv.refl ℂ (ℂ × K))))

end KingWalterExperiment
