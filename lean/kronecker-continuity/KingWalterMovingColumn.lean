import KingWalterFixedFrames
import KingWalterColumnPatch
import KingWalterMovingProjective

/-! Moving affine columns in a fixed projective space. The continuity of
the inverse coordinates follows from finite-dimensional recovery. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace KingWalterExperiment
open KroneckerScopedModuli Topology

variable {X H V : Type} [TopologicalSpace X]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem inverse_coordinates [FiniteDimensional ℂ V] (e : X → V ≃L[ℂ] H)
    (he : ∀ v, Continuous fun x => e x v) :
    Continuous fun p : X × H => (e p.1).symm p.2 := by
  let J := fun p : X × H => (e p.1).toLinearEquiv.toLinearMap
  let K := fun p : X × H => (e p.1).symm.toLinearEquiv.toLinearMap
  apply continuous_recover J K (fun v => (he v).comp continuous_fst)
    (fun p => (e p.1).symm.continuous) (fun p => (e p.1).symm_apply_apply)
  exact continuous_snd.congr (fun p => ((e p.1).apply_symm_apply p.2).symm)

theorem joint_linear_continuity [FiniteDimensional ℂ V] (f : X → V →ₗ[ℂ] H)
    (hf : ∀ v, Continuous fun x => f x v) :
    Continuous fun p : X × V => f p.1 p.2 := by
  have h : Continuous fun x => (f x).toContinuousLinearMap := by
    rw [continuous_clm_apply]
    exact hf
  exact (h.comp continuous_fst).clm_apply continuous_snd

theorem linear_affine_patch [FiniteDimensional ℂ V]
    (A : X → (ℂ × V) →ₗ[ℂ] H) (hA : ∀ x, Function.Bijective (A x))
    (hc : ∀ v, Continuous fun x => A x v) :
    ∃ u : X × V → H, Continuous u ∧ ∃ hu : ∀ z, u z ≠ 0,
      IsOpenEmbedding (fun z => (z.1,Projectivization.mk ℂ (u z) (hu z))) ∧
      ∀ z, u z = A z.1 (1,z.2) := by
  let e := fun x => (LinearEquiv.ofBijective (A x) (hA x)).toContinuousLinearEquiv
  have hi := inverse_coordinates e hc
  have he := joint_linear_continuity A hc
  let u := fun z : X × V => A z.1 (1,z.2)
  have hu (z : X × V) : u z ≠ 0 := affineVector_ne (e z.1).symm z.2
  have h : Continuous u := he.comp
    (show Continuous (fun z : X × V => (z.1,(1 : ℂ),z.2)) from
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  exact ⟨u,h,hu,moving_affine_openEmbedding (fun x => (e x).symm) hi he,fun _ => rfl⟩

theorem split_affine_patch {T W : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
    [FiniteDimensional ℂ T] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (L : X → V × T →ₗ[ℂ] H) (hL : ∀ x, Function.Bijective (L x))
    (h : ∀ v, Continuous fun x => L x v)
    (J : ℂ × W →ₗ[ℂ] V) (hJ : Function.Bijective J) :
    ∃ u : X × W × T → H, Continuous u ∧ ∃ hu : ∀ z, u z ≠ 0,
      IsOpenEmbedding (fun z => (z.1,Projectivization.mk ℂ (u z) (hu z))) ∧
      ∀ z, u z = L z.1 (J (1,z.2.1),z.2.2) := by
  let e := (LinearEquiv.prodAssoc ℂ ℂ W T).symm.trans
    ((LinearEquiv.ofBijective J hJ).prodCongr (LinearEquiv.refl ℂ T))
  let A := fun x => (L x).comp e.toLinearMap
  have ha (x) : Function.Bijective (A x) := (hL x).comp e.bijective
  exact linear_affine_patch A ha (fun v => h (e v))

end KingWalterExperiment
