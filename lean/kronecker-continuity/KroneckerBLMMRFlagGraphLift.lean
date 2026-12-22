import KroneckerBLMMRFlagGraph

/-!
# A filtered complement is a graph

Projection to the quotient coordinates identifies the complement with
the first summand. The splitting at each step gives a lift in the same
step. Its second coordinate defines the required filtered linear map.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Adapted

variable {R S T : Finset Label} {U : Spaces R} (d : Adapted R S T U)

private theorem graph_arm {V : Spaces R} (h : FilteredComplement U V) (t : Bool) :
    ∃ f : Fibre S t →ₗ[ℂ] Fibre T t,
      (∀ k x, x ∈ stepSpace S t k → f x ∈ stepSpace T t k) ∧
      ∀ x, x ∈ V t ↔ (d.e t x).2 = f (d.e t x).1 := by
  let a : V t →ₗ[ℂ] Fibre S t := (LinearMap.fst ℂ (Fibre S t) (Fibre T t)).comp
    ((d.e t).toLinearMap.comp (V t).subtype)
  have hinj : Function.Injective a := by
    intro x y hxy
    change (d.e t x.val).1 = (d.e t y.val).1 at hxy
    have hu : x.val - y.val ∈ U t := by
      rw [d.sub, map_sub]
      exact sub_eq_zero.mpr hxy
    have hz : x.val - y.val ∈ U t ⊓ V t := ⟨hu, (V t).sub_mem x.property y.property⟩
    have hi : U t ⊓ V t = ⊥ := congrFun h.1 t
    rw [hi] at hz
    change x.val - y.val = 0 at hz
    exact Subtype.ext (sub_eq_zero.mp hz)
  have proj (s : Fibre S t) (u v : Fibre R t) (hu : u ∈ U t)
      (he : u + v = (d.e t).symm (s,0)) : (d.e t v).1 = s := by
    have hh := congrArg (d.e t) he
    rw [map_add, LinearEquiv.apply_symm_apply] at hh
    have hf := congrArg Prod.fst hh
    change (d.e t u).1 + (d.e t v).1 = s at hf
    rwa [(d.sub t u).mp hu, zero_add] at hf
  have hsurj : Function.Surjective a := by
    intro s
    have ht : U t ⊔ V t = ⊤ := congrFun h.2.1 t
    have hm : (d.e t).symm (s,0) ∈ U t ⊔ V t := by rw [ht]; exact Submodule.mem_top
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hm
    exact ⟨⟨v,hv⟩, proj s u v hu he⟩
  let e := LinearEquiv.ofBijective a ⟨hinj,hsurj⟩
  let f : Fibre S t →ₗ[ℂ] Fibre T t := (LinearMap.snd ℂ (Fibre S t) (Fibre T t)).comp
    ((d.e t).toLinearMap.comp ((V t).subtype.comp e.symm.toLinearMap))
  have hf (v : V t) : (d.e t v.val).2 = f (d.e t v.val).1 := by
    change (d.e t v.val).2 = (d.e t (e.symm (e v)).val).2
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨f, ?_, ?_⟩
  · intro k s hs
    have hm : (d.e t).symm (s,0) ∈ stepSpace R t k := by
      rw [d.step, LinearEquiv.apply_symm_apply]
      exact ⟨hs, (stepSpace T t k).zero_mem⟩
    rw [← h.2.2 t k] at hm
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hm
    have hvf : (d.e t v).2 = f (d.e t v).1 := hf ⟨v,hv.1⟩
    rw [proj s u v hu.1 he] at hvf
    rw [← hvf]
    exact ((d.step t k v).mp hv.2).2
  · intro x
    constructor
    · exact fun hx => hf ⟨x,hx⟩
    · intro hx
      let v := e.symm (d.e t x).1
      have he : (d.e t v.val).1 = (d.e t x).1 := e.apply_symm_apply _
      have he' : (d.e t v.val).2 = (d.e t x).2 := by rw [hf v, he, hx]
      have hv : v.val = x := (d.e t).injective (Prod.ext he he')
      rw [← hv]
      exact v.property

theorem exists_graph {V : Spaces R} (h : FilteredComplement U V) :
    ∃ f : ∀ t, Fibre S t →ₗ[ℂ] Fibre T t,
      (∀ t k x, x ∈ stepSpace S t k → f t x ∈ stepSpace T t k) ∧ V = d.graph f := by
  choose f hstep hmem using fun t => graph_arm d h t
  refine ⟨f,hstep,?_⟩
  funext t
  apply Submodule.ext
  intro x
  exact (hmem t x).trans (d.mem_graph f t x).symm

end BLMMRPrimitive.Flags.Adapted
end
