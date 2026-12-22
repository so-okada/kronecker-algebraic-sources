import KroneckerBLMMRSmoothNormal

/-!
# An adapted chart from a linear incidence condition

The condition on representatives asks that points of Z near q a have
representatives near a in B. The tangent condition concerns only
intertwiners and linear subspaces, without using a manifold or an
Euler characteristic on the quotient.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace BLMMRPrimitive.Flags
open Filter Topology
open scoped ContDiff

variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X]
    {D : Set E} {q : D → X} {a : D} {N : Submodule ℂ E}

structure LinearLocus {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] {D : Set E} (q : D → X) (a : D) (B : Submodule ℂ E)
    (Z : Set X) : Prop where
  centre : a.val ∈ B
  into : ∀ b : D, b.val ∈ B → q b ∈ Z
  near : ∀ O ∈ 𝓝 a.val, ∀ᶠ x in 𝓝 (q a), x ∈ Z →
    ∃ b : D, b.val ∈ O ∧ b.val ∈ B ∧ q b = x

variable [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem SliceProjection.restrictPatch (P : SliceProjection q a N)
    (W : Set E) (hw : IsOpen W) (ha : a.val ∈ W) :
    ∃ Q : SliceProjection q a N, Q.patch ⊆ W ∧ Q.patch ⊆ P.patch :=
  ⟨⟨P.patch ∩ W,P.opened.inter hw,⟨P.centre,ha⟩,fun _ hx => P.sub hx.1,P.value,
    fun x hx => P.smooth x hx.1,fun x hx => P.normal x hx.1,
    fun b hb v hv h => P.detects b hb.1 v hv h.1⟩,Set.inter_subset_right,Set.inter_subset_left⟩

theorem OrbitEquations.axis_through (H : OrbitEquations V q)
    {B : Submodule ℂ E} {Z : Set X} (h : LinearLocus q a B Z)
    (hb : ∀ x ∈ B, ∀ y ∈ B, ∀ v, H.tangent a.val v ∈ B → H.pair (x,y) v ∈ B) :
    ∃ C : OrbitChart q (q a), ∀ u, C.chart u ∈ Z ↔ u.val.2 = 0 := by
  obtain ⟨F,hF,hF'⟩ := compatible_splitting (H.tangent a.val) B
  obtain ⟨P,hP⟩ := H.projection_preserving a F hF B h.centre hF' hb
  have hn := h.near _ (inter_mem (P.opened.mem_nhds P.centre) hP)
  obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp hn
  let W := (Subtype.val : D → E) '' (q ⁻¹' U)
  have hw : IsOpen W := H.opened.isOpenMap_subtypeVal _ (ho.preimage H.projection.continuous)
  obtain ⟨Q,hQ,hQ'⟩ := P.restrictPatch W hw ⟨a,hm,rfl⟩
  let N := H.sliceSpace a F
  obtain ⟨_,_,e,he⟩ := axis_basis (B.comap N.subtype)
  obtain ⟨C,_,_,hpatch,hc⟩ := Q.coordinates e
  refine ⟨C,?_⟩
  intro u
  obtain ⟨v,hv,hy⟩ := hc u
  rw [hy,← he]
  change q (C.representative u) ∈ Z ↔ (e v).val ∈ B
  constructor
  · intro hz
    have hp : a.val + (e v).val ∈ Q.patch := by
      rw [← hv]
      rw [← hpatch]
      exact C.into u.val u.property
    obtain ⟨b,hb',hbe⟩ := hQ hp
    have hbe' : b = C.representative u := Subtype.ext (hbe.trans hv.symm)
    subst b
    obtain ⟨d,⟨hd,hr⟩,hdB,hq⟩ := hu hb' hz
    have heq : P.value d.val = (e v).val :=
      (P.detects d hd _ (e v).property (hQ' hp)).mp
        (hq.trans (congrArg q (Subtype.ext hv)))
    rw [← heq]
    exact hr hdB
  · intro hvB
    apply h.into
    change C.lift u.val ∈ B
    rw [hv]
    exact B.add_mem h.centre hvB

end BLMMRPrimitive.Flags
end
