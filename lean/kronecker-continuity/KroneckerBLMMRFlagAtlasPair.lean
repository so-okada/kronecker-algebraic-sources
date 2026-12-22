import KroneckerBLMMREulerAtlas

/-!
# Finite good covers on products

Index the rectangles by pairs of patch indices. Intersecting a nonempty
family of rectangles amounts to intersecting the patches in each of the
two projected index sets. Both projected families are nonempty, even
when several rectangles share one of their factors.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def rectangleHomeomorph (U : Set X) (V : Set Y) :
    (U ×ˢ V : Set (X × Y)) ≃ₜ (U × V) where
  toFun z := (⟨z.val.1,z.property.1⟩, ⟨z.val.2,z.property.2⟩)
  invFun z := ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := (continuous_subtypeVal.fst.subtype_mk _).prodMk
    (continuous_subtypeVal.snd.subtype_mk _)
  continuous_invFun := (continuous_fst.subtypeVal.prodMk continuous_snd.subtypeVal).subtype_mk _

private theorem good_rectangle (U : Set X) (V : Set Y)
    (hu : IsEmpty U ∨ ContractibleSpace U) (hv : IsEmpty V ∨ ContractibleSpace V) :
    IsEmpty (U ×ˢ V : Set (X × Y)) ∨ ContractibleSpace (U ×ˢ V : Set (X × Y)) := by
  rcases hu with h | h
  · exact Or.inl ⟨fun z => h.false ⟨z.val.1,z.property.1⟩⟩
  rcases hv with k | k
  · exact Or.inl ⟨fun z => k.false ⟨z.val.2,z.property.2⟩⟩
  let : ContractibleSpace U := h
  let : ContractibleSpace V := k
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit U
  obtain ⟨f⟩ := ContractibleSpace.hequiv_unit V
  let : ContractibleSpace (U × V) :=
    ⟨⟨(e.prodCongr f).trans (Homeomorph.uniqueProd Unit Unit).toHomotopyEquiv⟩⟩
  exact Or.inr (rectangleHomeomorph U V).contractibleSpace

theorem GoodAtlas.pair (A : GoodAtlas X) (B : GoodAtlas Y) :
    ∃ C : GoodAtlas (X × Y), ∀ i, ∃ j k, C.patch i = A.patch j ×ˢ B.patch k := by
  let n := Fintype.card (Fin A.n × Fin B.n)
  let e : Fin n ≃ Fin A.n × Fin B.n := (Fintype.equivFin _).symm
  let f (i : Fin n) := (e i).1
  let g (i : Fin n) := (e i).2
  let P (i : Fin n) := A.patch (f i) ×ˢ B.patch (g i)
  have ho (i : Fin n) : IsOpen (P i) := (A.isOpen (f i)).prod (B.isOpen (g i))
  have hc (z : X × Y) : ∃ i, z ∈ P i := by
    obtain ⟨j,hj⟩ := A.cover z.1
    obtain ⟨k,hk⟩ := B.cover z.2
    refine ⟨e.symm (j,k), ?_⟩
    change z.1 ∈ A.patch (e (e.symm (j,k))).1 ∧ z.2 ∈ B.patch (e (e.symm (j,k))).2
    rw [e.apply_symm_apply]
    exact ⟨hj,hk⟩
  have hg (s : Finset (Fin n)) (hs : s.Nonempty) :
      IsEmpty (⋂ i ∈ s, P i : Set (X × Y)) ∨ ContractibleSpace (⋂ i ∈ s, P i : Set (X × Y)) := by
    have he : (⋂ i ∈ s, P i : Set (X × Y)) =
        (⋂ j ∈ s.image f, A.patch j : Set X) ×ˢ (⋂ k ∈ s.image g, B.patch k : Set Y) := by
      ext z
      simp only [P, Set.mem_iInter, Set.mem_prod, Finset.mem_image]
      constructor
      · intro hz
        constructor
        · rintro _ ⟨i,hi,rfl⟩
          exact (hz i hi).1
        · rintro _ ⟨i,hi,rfl⟩
          exact (hz i hi).2
      · rintro ⟨hx,hy⟩ i hi
        exact ⟨hx _ ⟨i,hi,rfl⟩,hy _ ⟨i,hi,rfl⟩⟩
    rw [he]
    exact good_rectangle _ _ (A.good _ (hs.image f)) (B.good _ (hs.image g))
  exact ⟨⟨n,P,ho,hc,hg⟩,fun i => ⟨f i,g i,rfl⟩⟩

end BLMMRPrimitive.Flags
end
