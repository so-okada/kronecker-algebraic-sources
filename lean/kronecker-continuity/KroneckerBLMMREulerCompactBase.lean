import KroneckerBLMMREulerCompactPatch

/-!
# From compact product charts to open product charts

Take compact neighbourhoods inside the given open sets. Finitely many
of their interiors cover the base. Intersecting the corresponding compact
sets with a closed subset of the base gives compact inverse images,
so the projection is continuous. Restriction to the interiors gives
the open charts.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

theorem locally_product_of_compact {X Y F : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace F] [CompactSpace X] [T2Space X]
    [T2Space Y] [CompactSpace F] (f : Y → X)
    (h : ∀ x : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧
      ∀ K : Set X, K ⊆ O → IsCompact K →
        ∃ e : (f ⁻¹' K : Set Y) ≃ₜ (K × F), ∀ y, (e y).1.val = f y.val) :
    Continuous f ∧ ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ e : (f ⁻¹' U : Set Y) ≃ₜ (U × F), ∀ y, (e y).1.val = f y.val := by
  classical
  choose O ho hx hchart using h
  choose K hn hsub hk using fun x => local_compact_nhds ((ho x).mem_nhds (hx x))
  have hi (x : X) : x ∈ interior (K x) := mem_interior_iff_mem_nhds.mpr (hn x)
  constructor
  · have cover : (Set.univ : Set X) ⊆ ⋃ x, interior (K x) :=
      fun x _ => Set.mem_iUnion.mpr ⟨x,hi x⟩
    obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
      (fun _ => isOpen_interior) cover
    apply continuous_iff_isClosed.mpr
    intro s hs
    have closed (x : X) : IsClosed (f ⁻¹' (K x ∩ s)) := by
      have hc : IsCompact (K x ∩ s) := (hk x).inter_right hs
      obtain ⟨e,_⟩ := hchart x (K x ∩ s) (Set.inter_subset_left.trans (hsub x)) hc
      let : CompactSpace (K x ∩ s : Set X) := isCompact_iff_compactSpace.mp hc
      apply IsCompact.isClosed
      exact isCompact_iff_compactSpace.mpr
        (e.symm.surjective.compactSpace e.symm.continuous)
    have he : f ⁻¹' s = ⋃ i : I, f ⁻¹' (K i.val ∩ s) := by
      ext y
      constructor
      · intro hy
        obtain ⟨x,hxi,hyx⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ (f y)))
        exact Set.mem_iUnion.mpr ⟨⟨x,hxi⟩,interior_subset hyx,hy⟩
      · intro hy
        obtain ⟨_,hy'⟩ := Set.mem_iUnion.mp hy
        exact hy'.2
    rw [he]
    exact isClosed_iUnion_of_finite fun i => closed i.val
  · intro x
    obtain ⟨e,he⟩ := hchart x (K x) (hsub x) (hk x)
    have hu : interior (K x) ⊆ K x := interior_subset
    refine ⟨interior (K x),isOpen_interior,hi x,restrictPatch f hu e he,?_⟩
    intro y
    exact he ⟨y.val,hu y.property⟩

end BLMMRPrimitive.Flags
end
