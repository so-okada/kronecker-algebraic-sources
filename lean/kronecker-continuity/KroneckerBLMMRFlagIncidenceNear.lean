import KroneckerBLMMRFlagProjectiveBundle
import KroneckerBLMMRFlagIncidenceTangent

/-!
# Nearby triangular representatives of changed orbits

Fix adapted coordinates on the full space. Over a compact neighbourhood
in the factor space the projective parameters form a compact space.
The image of the complement of an open patch is closed. This gives
nearby representatives in a prescribed open set of triangular tuples.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace BLMMRPrimitive.Flags
open Module Filter Topology

private theorem image_near {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Y] [T2Space Z] {g : Y → Z} (hg : Continuous g)
    (hi : Function.Injective g) {z : Z} (hz : Set.range g ∈ 𝓝 z)
    {W : Set Y} (hw : IsOpen W) (h : z ∈ g '' W) : g '' W ∈ 𝓝 z := by
  have hc : IsClosed (g '' Wᶜ) := (hw.isClosed_compl.isCompact.image hg).isClosed
  have hn : z ∈ (g '' Wᶜ)ᶜ := by
    obtain ⟨x,hx,rfl⟩ := h
    rintro ⟨y,hy,he⟩
    exact hy (hi he ▸ hx)
  refine Filter.mem_of_superset (inter_mem hz (hc.isOpen_compl.mem_nhds hn)) ?_
  rintro _ ⟨⟨y,rfl⟩,hy⟩
  exact ⟨y,Classical.byContradiction fun h' => hy ⟨y,h',rfl⟩,rfl⟩

variable {m n : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}
  {U : Spaces R} {K : Set (orbit (locus m w c S) × orbit (locus m w c T))}
  (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T) (he : S ∪ T = R)
  (d : Adapted R S T U) (hj : jumps U = T)

private theorem near_image {Y Z B : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace B] [CompactSpace Y] [T2Space Z] {g : Y → Z} (hg : Continuous g)
    (hi : Function.Injective g) {p : B → Y} (hp : IsOpenMap p) {q : B → Z}
    (he : ∀ b, g (p b) = q b) (b : B) (hz : Set.range g ∈ 𝓝 (q b))
    {U : Set B} (hu : U ∈ 𝓝 b) : q '' U ∈ 𝓝 (q b) := by
  obtain ⟨W,hw,hW,hb⟩ := mem_nhds_iff.mp hu
  have hm := image_near hg hi hz (hp W hW) ⟨p b,⟨b,hb,rfl⟩,he b⟩
  refine Filter.mem_of_superset hm ?_
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨y,hw hy,(he y).symm⟩

include hw hg in
private theorem faithful (P : BlockFamily m w c S T n K)
    (hp : ∀ x, P.base x = x.val) :
    ∃ g : K × lines n → orbit (nonsplit m w c R T), Continuous g ∧ Function.Injective g ∧
      (∀ x u, g (x,toLines n u) = P.point d hj ht he (x,u)) ∧
      factorMap hw hg ht he ⁻¹' K ⊆ Set.range g := by
  let F := factorMap (m := m) hw hg ht he
  let q := P.point d hj ht he
  obtain ⟨g,hg',hval⟩ := lines_descend q (P.continuous_point d hj ht he)
    (fun i u v => (P.point_eq d hj ht he hw hg i u v).mpr)
  have hgF (i : K) (l : lines n) : F (g (i,l)) = i.val := by
    obtain ⟨u,rfl⟩ := (toLines_quotient n).surjective l
    rw [hval]
    exact (P.projection d hj ht he hw hg (i,u)).trans (hp i)
  have hi : Function.Injective g := by
    rintro ⟨i,l⟩ ⟨j,k⟩ h
    have hij : i = j := Subtype.ext ((hgF i l).symm.trans ((congrArg F h).trans (hgF j k)))
    subst j
    obtain ⟨u,rfl⟩ := (toLines_quotient n).surjective l
    obtain ⟨u',rfl⟩ := (toLines_quotient n).surjective k
    rw [hval,hval] at h
    exact Prod.ext rfl ((P.point_eq d hj ht he hw hg i u u').mp h)
  refine ⟨g,hg',hi,hval,?_⟩
  intro z hz
  let i : K := ⟨F z,hz⟩
  obtain ⟨u,hu⟩ := P.exists_point hw hg ht he d hj i z (hp i).symm
  exact ⟨(i,toLines n u),(hval i u).trans hu⟩

include hw hg in
theorem BlockFamily.near_point [CompactSpace (orbit (locus m w c S) × orbit (locus m w c T))] (P : BlockFamily m w c S T n K)
    (hp : ∀ x, P.base x = x.val) (hk : IsCompact K)
    (x : K) (v : {v : Fin n → ℂ // v ≠ 0}) (hx : K ∈ 𝓝 x.val)
    (O : Set (Blocks m R R)) (ho : O ∈ 𝓝 (P.matrix d hj ht he (x,v)).val) :
    ∀ᶠ z in 𝓝 (P.point d hj ht he (x,v)), ∃ b : nonsplit m w c R T,
      b.val ∈ O ∧ Invariant b.val U ∧ Quotient.mk (orbitRel (nonsplit m w c R T)) b = z := by
  let := nonsplit_t2 m hw hg ht he
  let := lines_compact n
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let F := factorMap (m := m) hw hg ht he
  let q := P.point d hj ht he
  obtain ⟨g,hg',hi,hval,hsub⟩ := faithful hw hg ht he d hj P hp
  have hf : Continuous F := (factorMap_bundle hw hg ht he (P.left x) (P.right x)).1
  have hr : Set.range g ∈ 𝓝 (q (x,v)) := by
    have hfx : F (q (x,v)) = x.val := (P.projection d hj ht he hw hg (x,v)).trans (hp x)
    have hK : K ∈ 𝓝 (F (q (x,v))) := by rw [hfx]; exact hx
    exact Filter.mem_of_superset ((hf.continuousAt (x := q (x,v))).preimage_mem_nhds hK) hsub
  let p := fun a : K × {u : Fin n → ℂ // u ≠ 0} => (a.1,toLines n a.2)
  have hp' : IsOpenMap p := (Homeomorph.refl K).isOpenMap.prodMap (isOpenMap_toLines n)
  let A := fun a => (P.matrix d hj ht he a).val
  have hc : Continuous A := (P.continuous_matrix d hj ht he).subtypeVal
  have hm : q '' (A ⁻¹' O) ∈ 𝓝 (q (x,v)) :=
    near_image (q := q) (U := A ⁻¹' O) hg' hi hp' (fun a => hval a.1 a.2) (x,v) hr
      ((hc.continuousAt (x := (x,v))).preimage_mem_nhds ho)
  filter_upwards [hm] with z hz
  obtain ⟨⟨i,u⟩,hu,rfl⟩ := hz
  refine ⟨P.matrix d hj ht he (i,u),hu,?_,rfl⟩
  apply (mem_incidence d _).mp
  exact ⟨((P.left i).val,(P.right i).val,P.lift u.val),rfl⟩

include hw hg ht he in
theorem nearby_presentation [CompactSpace (orbit (locus m w c S) × orbit (locus m w c T))]
    (D : locus m w c S) (E : locus m w c T) (z : orbit (nonsplit m w c R T)) :
    ∃ a : nonsplit m w c R T, Quotient.mk (orbitRel (nonsplit m w c R T)) a = z ∧
      ∃ p : Presentation w c S T a.val, ∀ O ∈ 𝓝 a.val, ∀ᶠ z' in 𝓝 z,
        ∃ b : nonsplit m w c R T, b.val ∈ O ∧ Invariant b.val p.sub ∧
          Quotient.mk (orbitRel (nonsplit m w c R T)) b = z' := by
  let := locus_t2 m hw ht.1 c
  let := locus_t2 m hw ht.2.1 c
  let x := factorMap hw hg ht he z
  obtain ⟨O,ho,hx,hp⟩ := local_blocks hw hg ht
    (local_lifts_locus m hw ht.1 c) (local_lifts_locus m hw ht.2.1 c) D E x
  obtain ⟨K,hn,hsub,hk⟩ := local_compact_nhds (ho.mem_nhds hx)
  obtain ⟨P,hP⟩ := hp.restrict hsub
  let i : K := ⟨x,mem_of_mem_nhds hn⟩
  obtain ⟨V,hj',⟨e⟩⟩ := exists_adapted_pair ht.2.2.1 he
  obtain ⟨v,hv⟩ := P.exists_point hw hg ht he e hj' i z (hP i).symm
  refine ⟨P.matrix e hj' ht he (i,v),hv,
    e.present hj' (P.left i).property (P.right i).property (P.nz i v),?_⟩
  intro W hW
  rw [← hv]
  exact P.near_point hw hg ht he e hj' hP hk i v hn W hW

end BLMMRPrimitive.Flags
end
