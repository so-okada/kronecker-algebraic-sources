import KroneckerBLMMRFlagSplitModel

/-!
# Block form of an isomorphism carrying a filtered subobject to another

A map intertwining the subobjects induces isomorphisms on the
subobject and quotient. In adapted coordinates all three nonzero
blocks preserve the respective coordinate flags.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

structure BlockIso (S T : Finset Label) where
  b : ∀ t, Fibre S t ≃ₗ[ℂ] Fibre S t
  c : ∀ t, Fibre T t ≃ₗ[ℂ] Fibre T t
  f : ∀ t, Fibre S t →ₗ[ℂ] Fibre T t
  bstep : ∀ t k x, b t x ∈ stepSpace S t k ↔ x ∈ stepSpace S t k
  cstep : ∀ t k x, c t x ∈ stepSpace T t k ↔ x ∈ stepSpace T t k
  fstep : ∀ t k x, x ∈ stepSpace S t k → f t x ∈ stepSpace T t k

namespace Adapted

variable {R S T : Finset Label} {U V : Spaces R}

theorem block_iso (d : Adapted R S T U) (d' : Adapted R S T V)
    (g : ∀ t, Fibre R t ≃ₗ[ℂ] Fibre R t)
    (hg : ∀ t k x, g t x ∈ stepSpace R t k ↔ x ∈ stepSpace R t k)
    (hs : ∀ t x, g t x ∈ V t ↔ x ∈ U t) :
    ∃ F : BlockIso S T, ∀ t x, d'.e t (g t x) =
      (F.b t (d.e t x).1, F.f t (d.e t x).1 + F.c t (d.e t x).2) := by
  let M : ∀ t, (Fibre S t × Fibre T t) ≃ₗ[ℂ] (Fibre S t × Fibre T t) :=
    fun t => ((d.e t).symm.trans (g t)).trans (d'.e t)
  have sub (t : Bool) (x : Fibre S t × Fibre T t) : (M t x).1 = 0 ↔ x.1 = 0 := by
    change (d'.e t (g t ((d.e t).symm x))).1 = 0 ↔ _
    rw [← d'.sub, hs, d.sub, LinearEquiv.apply_symm_apply]
  have step (t : Bool) (k : ℕ) (x : Fibre S t × Fibre T t) :
      (M t x).1 ∈ stepSpace S t k ∧ (M t x).2 ∈ stepSpace T t k ↔
      x.1 ∈ stepSpace S t k ∧ x.2 ∈ stepSpace T t k := by
    change (d'.e t (g t ((d.e t).symm x))).1 ∈ stepSpace S t k ∧
      (d'.e t (g t ((d.e t).symm x))).2 ∈ stepSpace T t k ↔ _
    rw [← d'.step, hg, d.step, LinearEquiv.apply_symm_apply]
  let b : ∀ t, Fibre S t →ₗ[ℂ] Fibre S t :=
    fun t => (LinearMap.fst ℂ (Fibre S t) (Fibre T t)).comp
      ((M t).toLinearMap.comp (LinearMap.inl ℂ (Fibre S t) (Fibre T t)))
  let c : ∀ t, Fibre T t →ₗ[ℂ] Fibre T t :=
    fun t => (LinearMap.snd ℂ (Fibre S t) (Fibre T t)).comp
      ((M t).toLinearMap.comp (LinearMap.inr ℂ (Fibre S t) (Fibre T t)))
  let f : ∀ t, Fibre S t →ₗ[ℂ] Fibre T t :=
    fun t => (LinearMap.snd ℂ (Fibre S t) (Fibre T t)).comp
      ((M t).toLinearMap.comp (LinearMap.inl ℂ (Fibre S t) (Fibre T t)))
  have hz (t : Bool) (y : Fibre T t) : (M t (0, y)).1 = 0 :=
    (sub t (0, y)).mpr rfl
  have form (t : Bool) (x : Fibre S t × Fibre T t) :
      M t x = (b t x.1, f t x.1 + c t x.2) := by
    have h : M t x = M t (x.1, 0) + M t (0, x.2) := by
      rw [← map_add]
      apply congrArg (M t)
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    rw [h]
    apply Prod.ext
    · change (M t (x.1, 0)).1 + (M t (0, x.2)).1 = (M t (x.1, 0)).1
      rw [hz, add_zero]
    · rfl
  have hb (t : Bool) : Function.Bijective (b t) := by
    constructor
    · intro x y h
      apply sub_eq_zero.mp
      apply (sub t (x - y, 0)).mp
      change b t (x - y) = 0
      rw [map_sub, h, sub_self]
    · intro x
      obtain ⟨z, he⟩ := (M t).surjective (x, 0)
      rw [form] at he
      exact ⟨z.1, congrArg Prod.fst he⟩
  have hc (t : Bool) : Function.Bijective (c t) := by
    constructor
    · intro x y h
      have he : M t (0, x) = M t (0, y) :=
        Prod.ext ((hz t x).trans (hz t y).symm) h
      exact congrArg Prod.snd ((M t).injective he)
    · intro y
      obtain ⟨⟨x,z⟩, he⟩ := (M t).surjective (0, y)
      have hx : x = 0 := (sub t (x,z)).mp (congrArg Prod.fst he)
      subst x
      exact ⟨z, congrArg Prod.snd he⟩
  have left (t : Bool) (k : ℕ) (x : Fibre S t) (hx : x ∈ stepSpace S t k) :
      b t x ∈ stepSpace S t k ∧ f t x ∈ stepSpace T t k :=
    (step t k (x, 0)).mpr ⟨hx, (stepSpace T t k).zero_mem⟩
  have bs (t : Bool) (k : ℕ) (x : Fibre S t) :
      b t x ∈ stepSpace S t k ↔ x ∈ stepSpace S t k := by
    refine ⟨?_, fun hx => (left t k x hx).1⟩
    intro hx
    obtain ⟨z, he⟩ := (M t).surjective (b t x, 0)
    have hz' : z.1 ∈ stepSpace S t k := by
      refine ((step t k z).mp ?_).1
      rw [he]
      exact ⟨hx, (stepSpace T t k).zero_mem⟩
    rw [form] at he
    have hfst := congrArg Prod.fst he
    have hzx : z.1 = x := (hb t).1 hfst
    rwa [← hzx]
  have cs (t : Bool) (k : ℕ) (x : Fibre T t) :
      c t x ∈ stepSpace T t k ↔ x ∈ stepSpace T t k := by
    constructor
    · intro hx
      have h0 : (M t (0, x)).1 ∈ stepSpace S t k := by
        rw [hz]
        exact (stepSpace S t k).zero_mem
      exact ((step t k (0, x)).mp ⟨h0, hx⟩).2
    · intro hx
      exact ((step t k (0, x)).mpr ⟨(stepSpace S t k).zero_mem, hx⟩).2
  refine ⟨⟨fun t => LinearEquiv.ofBijective (b t) (hb t),
    fun t => LinearEquiv.ofBijective (c t) (hc t), f, bs, cs,
    fun t k x hx => (left t k x hx).2⟩, ?_⟩
  intro t x
  have he : d'.e t (g t x) = M t (d.e t x) := by
    change _ = d'.e t (g t ((d.e t).symm (d.e t x)))
    rw [LinearEquiv.symm_apply_apply]
  rw [he]
  exact form t (d.e t x)

end Adapted
end BLMMRPrimitive.Flags
end
