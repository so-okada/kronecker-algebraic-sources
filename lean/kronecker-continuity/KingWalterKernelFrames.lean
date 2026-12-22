import KingWalterCoreStabilization
import Mathlib.Analysis.Normed.Ring.Units

/-! A continuous idempotent admits local ambient frame changes carrying both
summands to their moving counterparts. The inverse varies continuously too. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace KingWalterExperiment

variable {X H : Type} [TopologicalSpace X] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [FiniteDimensional ℂ H] (R : X → H →ₗ[ℂ] H)

def kernelTransport (a x : X) : H →L[ℂ] H :=
  let P := (R a).toContinuousLinearMap
  let Q := (R x).toContinuousLinearMap
  Q.comp P + (1 - Q).comp (1 - P)

omit [TopologicalSpace X] in
theorem kernelTransport_apply (a x : X) (v : H) :
    kernelTransport R a x v = R x (R a v) + ((v - R a v) - R x (v - R a v)) := rfl

variable (hc : Continuous fun p : X × H => R p.1 p.2)
  (hid : ∀ x v, R x (R x v) = R x v)

include hc in
theorem kernelTransport_continuous (a : X) : Continuous (kernelTransport R a) := by
  rw [continuous_clm_apply]
  intro v
  simp only [kernelTransport_apply]
  have h (w : H) : Continuous (fun x => R x w) :=
    hc.comp (continuous_id.prodMk (continuous_const (y := w)))
  exact (h _).add (continuous_const.sub (h _))

omit [TopologicalSpace X] in
include hid in
theorem kernelTransport_center (a : X) : kernelTransport R a a = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [kernelTransport_apply, map_sub, hid, sub_self, sub_zero, add_comm, sub_add_cancel]
  rfl

omit [TopologicalSpace X] in
include hid in
theorem kernelTransport_intertwines (a x : X) (v : H) :
    R x (kernelTransport R a x v) = kernelTransport R a x (R a v) := by
  simp only [kernelTransport_apply,map_add,map_sub,hid,sub_self,map_zero,add_zero]

abbrev kernelPatch (U : Set X) := {p : U × H // R p.1.val p.2 = 0}

include hc hid in
theorem kernel_frames (a : X) :
    ∃ U : Set X, IsOpen U ∧ a ∈ U ∧ ∃ J K : U → H →L[ℂ] H,
      Continuous J ∧ Continuous K ∧
      (∀ x v, K x (J x v) = v) ∧ (∀ x v, J x (K x v) = v) ∧
      (∀ x v, R x.val (J x v) = J x (R a v)) ∧
      (∀ x v, R a (K x v) = K x (R x.val v)) := by
  let : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  let U := {x | IsUnit (kernelTransport R a x)}
  have ho : IsOpen U := Units.isOpen.preimage (kernelTransport_continuous R hc a)
  have ha : a ∈ U := by
    change IsUnit (kernelTransport R a a)
    rw [kernelTransport_center R hid]
    exact isUnit_one
  let J := fun x : U => kernelTransport R a x.val
  let K := fun x : U => Ring.inverse (J x)
  have hj : Continuous J := (kernelTransport_continuous R hc a).comp continuous_subtypeVal
  have hk : Continuous K := by
    rw [continuous_iff_continuousAt]
    intro x
    have hi : ContinuousAt Ring.inverse (J x) := by
      obtain ⟨u,hu⟩ := (show IsUnit (J x) from x.property)
      rw [← hu]
      exact NormedRing.inverse_continuousAt u
    exact hi.comp hj.continuousAt
  have hinv (x : U) : K x * J x = 1 ∧ J x * K x = 1 := by
    obtain ⟨u,hu⟩ := (show IsUnit (J x) from x.property)
    unfold K
    rw [← hu, Ring.inverse_unit]
    exact ⟨u.inv_val,u.val_inv⟩
  have hl (x : U) (v : H) : K x (J x v) = v :=
    congrArg (fun A : H →L[ℂ] H => A v) (hinv x).1
  have hr (x : U) (v : H) : J x (K x v) = v :=
    congrArg (fun A : H →L[ℂ] H => A v) (hinv x).2
  have h (x : U) (v : H) : R x.val (J x v) = J x (R a v) :=
    kernelTransport_intertwines R hid a x.val v
  refine ⟨U,ho,ha,J,K,hj,hk,hl,hr,h,?_⟩
  intro x v
  have he := congrArg (K x) (h x (K x v))
  rw [hr,hl] at he
  exact he.symm

include hc hid in
theorem kernel_local_product (a : X) :
    ∃ U : Set X, IsOpen U ∧ a ∈ U ∧
      ∃ e : (U × LinearMap.ker (R a)) ≃ₜ kernelPatch R U,
        ∀ p, (e p).val.1 = p.1 := by
  obtain ⟨U,ho,ha,J,K,hj,hk,hl,hr,hf,hg⟩ := kernel_frames R hc hid a
  let F : U × LinearMap.ker (R a) → kernelPatch R U := fun p =>
    ⟨(p.1,J p.1 p.2.val),by
      change R p.1.val (J p.1 p.2.val) = 0
      rw [hf, show R a p.2.val = 0 from p.2.property,map_zero]⟩
  let G : kernelPatch R U → U × LinearMap.ker (R a) := fun p =>
    (p.val.1,⟨K p.val.1 p.val.2,by
      rw [LinearMap.mem_ker,hg,p.property,map_zero]⟩)
  have hF : Continuous F :=
    (continuous_fst.prodMk ((hj.comp continuous_fst).clm_apply
      (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  have hG : Continuous G :=
    continuous_subtypeVal.fst.prodMk (((hk.comp continuous_subtypeVal.fst).clm_apply
      continuous_subtypeVal.snd).subtype_mk _)
  let e : (U × LinearMap.ker (R a)) ≃ₜ kernelPatch R U :=
    { toFun := F
      invFun := G
      left_inv := fun p => Prod.ext rfl (Subtype.ext (hl p.1 p.2.val))
      right_inv := fun p => Subtype.ext (Prod.ext rfl (hr p.val.1 p.val.2))
      continuous_toFun := hF
      continuous_invFun := hG }
  exact ⟨U,ho,ha,e,fun p => rfl⟩

variable {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (A : VectorBundleCore ℂ X V ι) {n : ℕ} (c : Fin n → ι) (f : Fin n → C(X,ℝ))

theorem coreComplement_local_product (hf : coreCover A c f) (a : X) :
    ∃ U : Set X, IsOpen U ∧ a ∈ U ∧
      ∃ e : (U × LinearMap.ker (coreProjection A c f a)) ≃ₜ kernelPatch (coreProjection A c f) U,
        ∀ p, (e p).val.1 = p.1 :=
  kernel_local_product _ (coreProjection_continuous A c f hf) (coreProjection_idempotent A c f hf) a

end KingWalterExperiment
