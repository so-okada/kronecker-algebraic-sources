import CompactOnlyReduction
import FiniteConnectedComponents

/-!
# Reduction to connected sets

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti KroneckerOrdinarySingularEuler
variable {σ : Type} [Fintype σ]

/-- A clopen piece is the union of the cells meeting it. -/
theorem semialgebraic_clopen_image {Y : Set (σ → ℝ)} (hs : IsSemialgebraic Y)
    {U : Set Y} (hu : IsClopen U) : IsSemialgebraic (Subtype.val '' U) := by
  classical
  obtain ⟨C, hf, _, hc, he⟩ := hs.exists_finite_isConnected_partition
  let D := {c ∈ C | (c ∩ (Subtype.val '' U)).Nonempty}
  have hd : D.Finite := hf.subset (fun _ h => h.1)
  have eq : Subtype.val '' U = ⋃₀ D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h : y.val ∈ ⋃₀ C := he.symm ▸ y.property
      obtain ⟨c, h1, h2⟩ := mem_sUnion.mp h
      exact mem_sUnion.mpr ⟨c, ⟨h1, y.val, h2, y, hy, rfl⟩, h2⟩
    · intro hx
      obtain ⟨c, ⟨h1, _, h2, y, hy, rfl⟩, hxc⟩ := mem_sUnion.mp hx
      have sub : c ⊆ Y := by
        rw [← he]
        exact fun _ hz => mem_sUnion_of_mem hz h1
      have hconn := isConnected_subtype_preimage (hc c h1).1 sub
      exact ⟨⟨x, sub hxc⟩, hu.connectedComponent_subset hy
        (hconn.subset_connectedComponent (show y ∈ Subtype.val ⁻¹' c from h2) hxc), rfl⟩
  rw [eq]
  have aux (E : Set (Set (σ → ℝ))) (h : E.Finite) (hsu : E ⊆ C) :
      IsSemialgebraic (⋃₀ E) := by
    induction E, h using Set.Finite.induction_on with
    | empty =>
      rw [sUnion_empty]
      simp
    | @insert a s _ _ ih =>
      rw [sUnion_insert]
      exact (hc a (hsu (mem_insert _ _))).2.union (ih (insert_subset_iff.mp hsu).2)
  exact aux D hd (fun _ h => h.1)

theorem admissible_of_components (X : TopCat.{0}) [Finite (ConnectedComponents X)]
    (h : ∀ U : Set X, IsClopen U → IsConnected U → Admissible (TopCat.of U)) :
    Admissible X := by
  classical
  let := Fintype.ofFinite (ConnectedComponents X)
  let U := fun i : ConnectedComponents X => {x : X | ConnectedComponents.mk x = i}
  have hc (i) : IsClosed (U i) ∧ IsConnected (U i) := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
    have eq : U (ConnectedComponents.mk x) = connectedComponent x :=
      Set.ext fun _ => ConnectedComponents.coe_eq_coe'
    rw [eq]
    exact ⟨isClosed_connectedComponent, isConnected_connectedComponent⟩
  have ho (i) : IsOpen (U i) := by
    have eq : (U i)ᶜ = ⋃ j : {j : ConnectedComponents X // j ≠ i}, U j.val := by
      ext x
      exact ⟨fun hx => mem_iUnion.mpr ⟨⟨_, hx⟩, rfl⟩, fun hx hi => by
        obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact j.property (Eq.trans (Eq.symm hj) hi)⟩
    rw [← isClosed_compl_iff, eq]
    exact isClosed_iUnion_of_finite fun j => (hc j.val).1
  apply admissible_of_finite_open_cover X U ho
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨ConnectedComponents.mk x, rfl⟩
  intro T ht
  rcases (⋂ i ∈ T, U i).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he]
    exact empty_admissible _
  obtain ⟨i, hi⟩ := ht
  have eq : (⋂ j ∈ T, U j) = U i := by
    apply Subset.antisymm (iInter₂_subset i hi)
    intro y hy
    exact mem_iInter₂.mpr fun j hj =>
      Eq.trans hy (Eq.trans (Eq.symm (mem_iInter₂.mp hx i hi)) (mem_iInter₂.mp hx j hj))
  rw [eq]
  exact h _ ⟨(hc i).1, ho i⟩ (hc i).2

#print axioms KingDimcaExperiment.semialgebraic_clopen_image
#print axioms KingDimcaExperiment.admissible_of_components

def ConnectedCompactTriangulation : Prop :=
  ∀ (J : Type) [Fintype J] (Z : Set (J → ℝ)), IsCompact Z → TauCeti.IsSemialgebraic Z → IsConnected Z →
    ∃ ι : Type, ∃ _ : Fintype ι, ∃ K : PreAbstractSimplicialComplex ι,
      Nonempty (Z ≃ₜ polyhedralCarrier K)

theorem connected_closed_admissible (ht : ConnectedCompactTriangulation)
    {σ : Type} [Fintype σ] {Y : Set (σ → ℝ)} (hy : IsClosed Y)
    (hs : TauCeti.IsSemialgebraic Y) (hconn : IsConnected Y) : Admissible (TopCat.of Y) := by
  obtain ⟨J, hj, Z, hk, hz, hc, h⟩ := compact_or_punctured_preserving_connectedness hy hs
  obtain ⟨ι, hι, K, ⟨e⟩⟩ := ht J Z hk hz (hc hconn)
  rcases h with h | ⟨p, h⟩
  · obtain ⟨u⟩ := h
    exact admissible_of_homotopyEquiv (Y := TopCat.of (polyhedralCarrier K)) (u.trans e).toHomotopyEquiv
      (polyhedralCarrier_admissible K)
  · obtain ⟨u⟩ := h
    exact admissible_of_homotopyEquiv (Y := TopCat.of ({e p}ᶜ : Set (polyhedralCarrier K)))
      (u.trans (punctureHomeomorph e p)).toHomotopyEquiv
      (punctured_polyhedron_admissible K (e p))

theorem admissible_by_connected_compacts (ht : ConnectedCompactTriangulation)
    {Y : Set (σ → ℝ)} (hy : IsClosed Y) (hs : IsSemialgebraic Y) :
    Admissible (TopCat.of Y) := by
  let : Finite (ConnectedComponents Y) := finite_connectedComponents_semialgebraic hs
  apply admissible_of_components (TopCat.of Y)
  intro U hu hc
  have he : Topology.IsClosedEmbedding (Subtype.val : Y → σ → ℝ) := hy.isClosedEmbedding_subtypeVal
  have e : U ≃ₜ (Subtype.val '' U) := he.toIsEmbedding.homeomorphImage U
  exact admissible_of_homotopyEquiv (Y := TopCat.of (Subtype.val '' U)) e.toHomotopyEquiv
    (connected_closed_admissible ht (he.isClosedMap _ hu.1) (semialgebraic_clopen_image hs hu)
      (hc.image _ continuous_subtypeVal.continuousOn))

theorem realization_of_connectedCompactTriangulation (ht : ConnectedCompactTriangulation)
    (D : KroneckerPublishedModuli.Datum) :
    Nonempty (KroneckerScopedRealization.Realization D) := by
  obtain ⟨J, hj, Y, hy, hs, ⟨e⟩⟩ :=
    semialgebraic_quotient D.source D.target D.dimension D.weight
  let u : KroneckerPublishedModuli.canonical D ≃ₜ Y := e
  exact ⟨{ space := KroneckerPublishedModuli.canonical D
           presentation := KroneckerScopedCanonicalGeometry.canonicalPresentation D
           admissible := admissible_of_homotopyEquiv (Y := TopCat.of Y) u.toHomotopyEquiv
             (admissible_by_connected_compacts ht hy hs) }⟩

end KingDimcaExperiment
#print axioms KingDimcaExperiment.connected_closed_admissible
#print axioms KingDimcaExperiment.admissible_by_connected_compacts
#print axioms KingDimcaExperiment.realization_of_connectedCompactTriangulation
