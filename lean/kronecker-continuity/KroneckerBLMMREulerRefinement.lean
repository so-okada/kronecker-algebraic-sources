import KroneckerBLMMREulerAtlas

/-!
# A finite refinement with a common index on each intersection

First cover the space by the interiors of finitely many compact sets
inside the prescribed neighbourhoods. At a point, avoid all those
compact sets which miss it. Impose the local conditions belonging to
the remaining indices simultaneously. Any common point of the final
patches then gives a common index for those conditions.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

theorem finite_refinement {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (W : X → Set X) (P : X → Set X → Prop) (ho : ∀ x, IsOpen (W x)) (hx : ∀ x, x ∈ W x)
    (small : ∀ (x : X) (I : Finset X), (∀ i ∈ I, x ∈ W i) →
      ∀ O : Set X, IsOpen O → x ∈ O →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ ∀ i ∈ I, P i U)
    (D : X → Set X) (hd : ∀ x, IsOpen (D x)) (hm : ∀ x, x ∈ D x) :
    ∃ (n : ℕ) (U : Fin n → Set X), (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
      (∀ i, ∃ x K, U i ⊆ K ∧ IsCompact K ∧ K ⊆ D x) ∧
      (∀ s : Finset (Fin n), s.Nonempty → (⋂ j ∈ s, U j : Set X).Nonempty →
        ∃ i : X, ∀ j ∈ s, P i (U j)) := by
  classical
  choose K hn hs hk using fun i => local_compact_nhds ((ho i).mem_nhds (hx i))
  have cover : (Set.univ : Set X) ⊆ ⋃ i, interior (K i) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hn x)⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun i => interior (K i))
    (fun _ => isOpen_interior) cover
  have patch (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      (∃ C : Set X, U ⊆ C ∧ IsCompact C ∧ C ⊆ D x) ∧
      ∀ i ∈ I, ∀ y ∈ U, y ∈ K i → P i U := by
    let J := I.filter fun i => x ∈ K i
    let L := I.filter fun i => x ∉ K i
    have hj : ∀ i ∈ J, x ∈ W i :=
      fun i hi => hs i (Finset.mem_filter.mp hi).2
    let B := ⋃ i : L, K i.val
    have hb : IsClosed B := isClosed_iUnion_of_finite fun i : L => (hk i.val).isClosed
    have hxb : x ∉ B := by
      intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      exact (Finset.mem_filter.mp i.property).2 hi
    obtain ⟨C,hc,hcd,hk'⟩ := local_compact_nhds ((hd x).mem_nhds (hm x))
    obtain ⟨U,hu,hxu,hsub,hp⟩ := small x J hj (interior C ∩ Bᶜ)
      (isOpen_interior.inter hb.isOpen_compl) ⟨mem_interior_iff_mem_nhds.mpr hc,hxb⟩
    refine ⟨U,hu,hxu,⟨C,fun _ hy => interior_subset (hsub hy).1,hk',hcd⟩,?_⟩
    intro i hi y hy hyi
    apply hp i
    refine Finset.mem_filter.mpr ⟨hi,?_⟩
    by_contra hn'
    have hil : i ∈ L := Finset.mem_filter.mpr ⟨hi,hn'⟩
    exact (hsub hy).2 (Set.mem_iUnion.mpr ⟨⟨i,hil⟩,hyi⟩)
  choose V hv using patch
  have cover' : (Set.univ : Set X) ⊆ ⋃ x, V x :=
    fun x _ => Set.mem_iUnion.mpr ⟨x,(hv x).2.1⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover V (fun x => (hv x).1) cover'
  let e : Fin S.card ≃ ↥S := S.equivFin.symm
  refine ⟨S.card,fun j => V (e j).val,fun j => (hv (e j).val).1,?_,?_,?_⟩
  · intro x
    obtain ⟨i,hi,hxi⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    refine ⟨j,?_⟩
    change x ∈ V (e j).val
    rw [hj]
    exact hxi
  · intro j
    exact ⟨(e j).val,(hv (e j).val).2.2.1⟩
  · rintro s _ ⟨y,hy⟩
    obtain ⟨i,hi,hyi⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ y))
    refine ⟨i,?_⟩
    intro j hj
    have hyj := Set.mem_iInter.mp (Set.mem_iInter.mp hy j) hj
    exact (hv (e j).val).2.2.2 i hi y hyj (interior_subset hyi)

end BLMMRPrimitive.Flags
end
