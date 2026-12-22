import KroneckerBLMMREulerTrivial

/-!
# Product charts over compact neighbourhoods

A continuous injective parametrization of a full inverse image by a
compact product is a homeomorphism onto that inverse image. Its first
coordinate gives the projection. For any closed set in the base,
the inverse image is a finite union of closed images of compact sets.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
  [CompactSpace F] [T2Space Y]

theorem compact_patch_homeomorph (f : Y → X) {K : Set X} (hk : IsCompact K)
    (g : K × F → Y) (hg : Continuous g) (hi : Function.Injective g)
    (hp : ∀ z, f (g z) = z.1.val) (hs : ∀ y, f y ∈ K → ∃ z, g z = y) :
    ∃ e : (f ⁻¹' K : Set Y) ≃ₜ (K × F), ∀ y, (e y).1.val = f y.val := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hm (z : K × F) : g z ∈ f ⁻¹' K := by
    change f (g z) ∈ K
    rw [hp]
    exact z.1.property
  let p : K × F → (f ⁻¹' K : Set Y) := fun z => ⟨g z, hm z⟩
  have cp : Continuous p := hg.subtype_mk hm
  have hb : Function.Bijective p := by
    constructor
    · intro a b h
      exact hi (congrArg Subtype.val h)
    · intro y
      obtain ⟨z,hz⟩ := hs y.val y.property
      exact ⟨z, Subtype.ext hz⟩
  let e := Equiv.ofBijective p hb
  have ce : Continuous e := cp
  have ci : Continuous e.symm := by
    apply continuous_iff_isClosed.mpr
    intro s hsc
    have he : e.symm ⁻¹' s = e '' s := by
      ext y
      constructor
      · intro hy
        exact ⟨e.symm y,hy,e.apply_symm_apply y⟩
      · rintro ⟨z,hz,rfl⟩
        change e.symm (e z) ∈ s
        rwa [e.symm_apply_apply]
    rw [he]
    exact ce.isClosedMap s hsc
  refine ⟨{ toEquiv := e.symm, continuous_toFun := ci, continuous_invFun := ce }, ?_⟩
  intro y
  have hy : g (e.symm y) = y.val := congrArg Subtype.val (e.apply_symm_apply y)
  exact (hp (e.symm y)).symm.trans (congrArg f hy)

theorem LocalProduct.of_compact_patches (A : GoodAtlas X) (f : Y → X)
    (h : ∀ i, ∃ K : Set X, A.patch i ⊆ K ∧ IsCompact K ∧
      ∃ g : K × F → Y, Continuous g ∧ Function.Injective g ∧
        (∀ z, f (g z) = z.1.val) ∧ (∀ y, f y ∈ K → ∃ z, g z = y)) :
    LocalProduct X Y F := by
  choose K hK using h
  have hf : Continuous f := by
    apply continuous_iff_isClosed.mpr
    intro s hs
    have closed (i : Fin A.n) : IsClosed (f ⁻¹' K i ∩ f ⁻¹' s) := by
      obtain ⟨_,hk,g,hg,_,hp,hcov⟩ := hK i
      let : CompactSpace (K i) := isCompact_iff_compactSpace.mp hk
      let q : K i × F → X := fun z => z.1.val
      have hq : Continuous q := continuous_fst.subtypeVal
      have he : f ⁻¹' K i ∩ f ⁻¹' s = g '' (q ⁻¹' s) := by
        ext y
        constructor
        · rintro ⟨hy,hy'⟩
          obtain ⟨z,rfl⟩ := hcov y hy
          refine ⟨z,?_,rfl⟩
          change f (g z) ∈ s at hy'
          rw [hp] at hy'
          exact hy'
        · rintro ⟨z,hz,rfl⟩
          change f (g z) ∈ K i ∧ f (g z) ∈ s
          rw [hp]
          exact ⟨z.1.property,hz⟩
      rw [he]
      exact hg.isClosedMap _ (hs.preimage hq)
    have he : f ⁻¹' s = ⋃ i, f ⁻¹' K i ∩ f ⁻¹' s := by
      ext y
      constructor
      · intro hy
        obtain ⟨i,hi⟩ := A.cover (f y)
        exact Set.mem_iUnion.mpr ⟨i,(hK i).1 hi,hy⟩
      · intro hy
        obtain ⟨_,hy'⟩ := Set.mem_iUnion.mp hy
        exact hy'.2
    rw [he]
    exact isClosed_iUnion_of_finite closed
  refine ⟨A,f,hf,?_⟩
  rintro s ⟨i,hi⟩
  obtain ⟨hu,hk,g,hg,hj,hp,hcov⟩ := hK i
  obtain ⟨e,he⟩ := compact_patch_homeomorph f hk g hg hj hp hcov
  have hsub : (⋂ j ∈ s, A.patch j : Set X) ⊆ A.patch i := Set.iInter₂_subset i hi
  exact ⟨restrictPatch f (hsub.trans hu) e he⟩

end BLMMRPrimitive.Flags
end
