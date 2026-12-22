import KingWalterAmbientOperator

/-! Linear parametrizations of images of continuous idempotents, their
complements and the extended target. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open scoped Topology

variable {V W H K T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup T] [NormedSpace ℂ T]

def fixedFrame (P : H →ₗ[ℂ] H) (a : V →ₗ[ℂ] H) : Prop :=
  Function.Injective a ∧ ∀ w, P w = w ↔ ∃ v, a v = w

def nullFrame (P : H →ₗ[ℂ] H) (a : V →ₗ[ℂ] H) : Prop :=
  Function.Injective a ∧ ∀ w, P w = 0 ↔ ∃ v, a v = w

theorem fixedFrame_change {P : H →ₗ[ℂ] H} {a : V →ₗ[ℂ] H} (ha : fixedFrame P a)
    (b : W →ₗ[ℂ] V) (hb : Function.Bijective b) : fixedFrame P (a.comp b) := by
  refine ⟨ha.1.comp hb.1,?_⟩
  intro w
  rw [ha.2]
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨u,rfl⟩ := hb.2 v
    exact ⟨u,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨b u,rfl⟩

variable {X Z ι : Type} [TopologicalSpace X] [TopologicalSpace Z]
  {A : VectorBundleCore ℂ X V ι} {q : X → Z} {R : Z → H →ₗ[ℂ] H}
  {j : X → V →ₗ[ℂ] H} {r : X → H →ₗ[ℂ] V}

theorem realized_frame (ha : realizesCore q A R j r) (x : X) : fixedFrame (R (q x)) (j x) := by
  obtain ⟨_,_,_,hl,hr⟩ := ha
  refine ⟨Function.LeftInverse.injective (show Function.LeftInverse (r x) (j x) from hl x),?_⟩
  intro w
  constructor
  · intro hw
    exact ⟨r x w,(hr x w).trans hw⟩
  · rintro ⟨v,rfl⟩
    rw [← hr,hl]

theorem realized_split (ha : realizesCore q A R j r) (x : X)
    (a : V ≃ₗ[ℂ] V) (l : T →ₗ[ℂ] H) (hl : nullFrame (R (q x)) l) :
    Function.Bijective (fun p : V × T => j x (a p.1) + l p.2) := by
  obtain ⟨_,_,_,hj,hr⟩ := ha
  have h0 (t : T) : r x (l t) = 0 := by
    have he := (hl.2 (l t)).mpr ⟨t,rfl⟩
    rw [← hr] at he
    exact (hj x _).symm.trans ((congrArg (r x) he).trans (map_zero _))
  constructor
  · rintro ⟨v,t⟩ ⟨w,u⟩ h
    change j x (a v) + l t = j x (a w) + l u at h
    have he := congrArg (r x) h
    rw [map_add,map_add,hj,hj,h0,h0,add_zero,add_zero] at he
    have h' := a.injective he
    subst w
    exact Prod.ext rfl (hl.1 (add_left_cancel h))
  · intro w
    have h : R (q x) (w - j x (r x w)) = 0 := by
      rw [← hr,map_sub,hj,sub_self,map_zero]
    obtain ⟨t,ht⟩ := (hl.2 _).mp h
    refine ⟨(a.symm (r x w),t),?_⟩
    change j x (a (a.symm (r x w))) + l t = w
    rw [a.apply_symm_apply,ht,add_comm,sub_add_cancel]

omit [TopologicalSpace Z] in
theorem target_frame {S : Z → K →ₗ[ℂ] K} (z : Z)
    {a : W →ₗ[ℂ] K} {l : T →ₗ[ℂ] H} (ha : fixedFrame (S z) a) (hl : nullFrame (R z) l) :
    fixedFrame (sumProjection R S z) (a.prodMap l) := by
  constructor
  · intro v w h
    exact Prod.ext (ha.1 (congrArg Prod.fst h)) (hl.1 (congrArg Prod.snd h))
  · rintro ⟨v,w⟩
    constructor
    · intro h
      have hv : S z v = v := congrArg Prod.fst h
      have hw : w - R z w = w := congrArg Prod.snd h
      have he : R z w = 0 := by
        have hz := sub_eq_iff_eq_add.mp hw
        exact add_left_cancel (hz.symm.trans (add_zero w).symm)
      obtain ⟨p,hp⟩ := (ha.2 v).mp hv
      obtain ⟨t,ht⟩ := (hl.2 w).mp he
      exact ⟨(p,t),Prod.ext hp ht⟩
    · rintro ⟨p,hp⟩
      have hv := (ha.2 v).mpr ⟨p.1,congrArg Prod.fst hp⟩
      have hw := (hl.2 w).mpr ⟨p.2,congrArg Prod.snd hp⟩
      exact Prod.ext hv (show w - R z w = w by rw [hw,sub_zero])

theorem nullFrame_neighborhood [FiniteDimensional ℂ H] (hr : projectionFamily R) (z : Z) :
    ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧ ∃ l : U → LinearMap.ker (R z) →ₗ[ℂ] H,
      (∀ t, Continuous fun x => l x t) ∧ ∀ x, nullFrame (R x.val) (l x) := by
  obtain ⟨U,ho,hz,J,K,hj,_,h₁,h₂,h₃,h₄⟩ := kernel_frames R hr.1 hr.2 z
  let l := fun x : U => (J x).toLinearMap.comp (LinearMap.ker (R z)).subtype
  refine ⟨U,ho,hz,l,fun t => hj.clm_apply (continuous_const (y := t.val)),?_⟩
  intro x
  constructor
  · intro a b h
    have he : J x a.val = J x b.val := h
    exact Subtype.ext ((Function.LeftInverse.injective
      (show Function.LeftInverse (K x) (J x) from h₁ x)) he)
  · intro w
    constructor
    · intro hw
      have h : R z (K x w) = 0 := by rw [h₄,hw,map_zero]
      exact ⟨⟨K x w,h⟩,h₂ x w⟩
    · rintro ⟨t,rfl⟩
      change R x.val (J x t.val) = 0
      rw [h₃,show R z t.val = 0 from t.property,map_zero]

end KingWalterExperiment
