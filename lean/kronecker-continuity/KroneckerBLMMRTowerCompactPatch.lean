import KroneckerBLMMRTowerPatches
import KroneckerBLMMREulerCompactBase

/-!
# Compact total spaces and local lifts over a compact base

Choose compact neighbourhoods inside the given product charts. Their
interiors have a finite subcover, and the inverse image of each compact
neighbourhood is a compact product. The same interiors give domains
for the local lifts.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

theorem compact_products {X Y F : TopCat.{0}} {A : Type} [TopologicalSpace A]
    [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace F]
    (f : Y → X) (q : A → Y) (hf : Continuous f)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ K : Set X, IsCompact K → K ⊆ U →
        ∃ g : K × F → Y, Continuous g ∧ Function.Injective g ∧
          (∀ z, f (g z) = z.1.val) ∧ (∀ y, f y ∈ K → ∃ z, g z = y) ∧
          ∀ z, ∃ O : Set (K × F), IsOpen O ∧ z ∈ O ∧
            ∃ r : O → A, Continuous r ∧ ∀ u, q (r u) = g u.val) :
    CompactSpace Y ∧
      (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∃ e : (f ⁻¹' U : Set Y) ≃ₜ (U × F), ∀ y, (e y).1.val = f y.val) ∧
      ∀ y : Y, ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧
        ∃ a : O → A, Continuous a ∧ ∀ u, q (a u) = u.val := by
  classical
  choose U ho hu charts using h
  have product (x : X) (K : Set X) (hs : K ⊆ U x) (hc : IsCompact K) :
      ∃ e : (f ⁻¹' K : Set Y) ≃ₜ (K × F), ∀ y, (e y).1.val = f y.val := by
    obtain ⟨g,hg,hi,hp,hcov,_⟩ := charts x K hc hs
    exact compact_patch_homeomorph f hc g hg hi hp hcov
  choose K hn hsub hk using fun x => local_compact_nhds ((ho x).mem_nhds (hu x))
  have hi (x : X) : x ∈ interior (K x) := mem_interior_iff_mem_nhds.mpr (hn x)
  refine ⟨?_,?_,?_⟩
  · have cover : (Set.univ : Set X) ⊆ ⋃ x, interior (K x) :=
      fun x _ => Set.mem_iUnion.mpr ⟨x,hi x⟩
    obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
      (fun _ => isOpen_interior) cover
    have he : (Set.univ : Set Y) = ⋃ i : I, f ⁻¹' K i.val := by
      symm
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨x,hxi,hy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ (f y)))
      exact Set.mem_iUnion.mpr ⟨⟨x,hxi⟩,(show f y ∈ K x from interior_subset hy)⟩
    constructor
    rw [he]
    apply isCompact_iUnion
    intro i
    obtain ⟨e,_⟩ := product i.val (K i.val) (hsub i.val) (hk i.val)
    let : CompactSpace (K i.val) := isCompact_iff_compactSpace.mp (hk i.val)
    exact isCompact_iff_compactSpace.mpr (e.symm.surjective.compactSpace e.symm.continuous)
  · exact (locally_product_of_compact (F := F) f (fun x => ⟨U x,ho x,hu x,product x⟩)).2
  · intro y
    obtain ⟨g,hg,hj,_,hcov,hl⟩ := charts (f y) (K (f y)) (hk (f y)) (hsub (f y))
    let : CompactSpace (K (f y)) := isCompact_iff_compactSpace.mp (hk (f y))
    exact lift_from_patch q (P := f ⁻¹' interior (K (f y))) (isOpen_interior.preimage hf)
      g hg hj (fun p => hcov p.val (interior_subset p.property)) hl y (hi (f y))

end BLMMRPrimitive.Flags.Tower
end
