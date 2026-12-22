import KroneckerBLMMRSmoothSeparation

/-!
# Projection to a linear slice

On an open set of matrices the analytic correction is a complete
invariant for equality of orbits. The image matrix is a representative
in the given subspace. An input already on the slice is fixed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace BLMMRPrimitive.Flags
open Filter Topology
open scoped ContDiff

variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X]
    {D : Set E} {q : D → X}

structure SliceProjection {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] {D : Set E} (q : D → X) (a : D) (N : Submodule ℂ E) where
  patch : Set E
  opened : IsOpen patch
  centre : a.val ∈ patch
  sub : patch ⊆ D
  value : E → E
  smooth : ∀ x ∈ patch, ContDiffAt ℂ ω value x
  normal : ∀ x ∈ patch, value x ∈ N
  detects : ∀ z : D, z.val ∈ patch → ∀ v ∈ N, ∀ h : a.val + v ∈ patch,
    q z = q ⟨a.val + v,sub h⟩ ↔ value z.val = v

namespace OrbitEquations
variable [FiniteDimensional ℂ E] (H : OrbitEquations V q) (a : D)
    (F : E →L[ℂ] V) (hF : ∀ v, H.tangent a.val (F (H.tangent a.val v)) = H.tangent a.val v)

include hF in
theorem projection_preserving (B : Submodule ℂ E) (haB : a.val ∈ B)
    (hF' : ∀ x ∈ B, H.tangent a.val (F x) ∈ B)
    (hb : ∀ x ∈ B, ∀ y ∈ B, ∀ v, H.tangent a.val v ∈ B → H.pair (x,y) v ∈ B) :
    ∃ P : SliceProjection q a (H.sliceSpace a F), ∀ᶠ x in 𝓝 a.val, x ∈ B → P.value x ∈ B := by
  obtain ⟨U,hu,h0,hsep⟩ := H.separate a F hF
  obtain ⟨z,hz,hz0,heB,he⟩ := H.analytic_equation_on a.val F B hF' hb
  let d : E → E := fun x => x - a.val
  have hd : ContDiff ℂ ω d := contDiff_id.sub contDiff_const
  have hd0 : d a.val = 0 := sub_self _
  have ht : Tendsto d (𝓝 a.val) (𝓝 0) := hd0 ▸ hd.continuous.continuousAt
  let k := z ∘ d
  have hk : ContDiffAt ℂ ω k a.val :=
    (show ContDiffAt ℂ ω z (d a.val) by rw [hd0]; exact hz).comp _ hd.contDiffAt
  have hk0 : k a.val = 0 := (congrArg z hd0).trans hz0
  let p := H.normal a.val F ∘ k
  have hp : ContDiffAt ℂ ω p a.val := (H.normal a.val F).contDiff.comp_contDiffAt _ hk
  have hp0 : p a.val = 0 := (congrArg (H.normal a.val F) hk0).trans (map_zero _)
  have hpU : ∀ᶠ x in 𝓝 a.val, p x ∈ U :=
    hp.continuousAt (hu.mem_nhds (hp0.symm ▸ h0))
  have hpD : ∀ᶠ x in 𝓝 a.val, a.val + p x ∈ D := by
    have h : ContinuousAt (fun x => a.val + p x) a.val := continuousAt_const.add hp.continuousAt
    exact h (H.opened.mem_nhds (by simp [hp0]))
  have hn : ∀ᶠ x in 𝓝 a.val, H.unit + F (k x) ≠ 0 := by
    have h : ContinuousAt (fun x => H.unit + F (k x)) a.val :=
      continuousAt_const.add (F.continuous.continuousAt.comp hk.continuousAt)
    exact h.eventually_ne (by simpa [hk0] using H.nonzero)
  have hxD : ∀ᶠ x in 𝓝 a.val, x ∈ D := H.opened.mem_nhds a.property
  have hxU : ∀ᶠ x in 𝓝 a.val, d x ∈ U := ht (hu.mem_nhds h0)
  have hall := (((((hxD.and hxU).and hpU).and hpD).and hn).and
    ((ht.eventually he).and (hp.eventually (by simp))))
  obtain ⟨W,hW,hw,ha⟩ := mem_nhds_iff.mp hall
  have hsub : W ⊆ D := fun _ hx => (hW hx).1.1.1.1.1
  refine ⟨⟨W,hw,ha,hsub,p,fun x hx => (hW hx).2.2,
    fun x _ => H.normal_mem a F hF (k x),?_⟩,?_⟩
  rotate_left
  ·
    filter_upwards [ht.eventually heB] with x h
    exact fun hx => h (B.sub_mem hx haB)
  intro b hb v hv h
  obtain ⟨⟨⟨⟨⟨_,_⟩,hp'⟩,hd'⟩,hn'⟩,he',_⟩ := hW hb
  have hv' : v ∈ U := by
    have hh : d (a.val + v) ∈ U := (hW h).1.1.1.1.2
    rwa [show d (a.val+v) = v by unfold d; abel] at hh
  have hq : q ⟨a.val + p b.val,hd'⟩ = q b := by
    apply (H.same _ _).mpr
    refine ⟨H.unit + F (k b.val),hn',?_⟩
    rw [show a.val + d b.val = b.val by unfold d; abel] at he'
    exact he'
  constructor
  · intro hq'
    exact hsep _ hp' v hv' (H.normal_mem a F hF _) hv hd' (hsub h) (hq.trans hq')
  · intro heq
    subst v
    exact hq.symm

include hF in
theorem projection_exists : Nonempty (SliceProjection q a (H.sliceSpace a F)) := by
  obtain ⟨P,_⟩ := H.projection_preserving a F hF ⊤ Submodule.mem_top
    (fun _ _ => Submodule.mem_top) (fun _ _ _ _ _ _ => Submodule.mem_top)
  exact ⟨P⟩

end OrbitEquations
end BLMMRPrimitive.Flags
end
