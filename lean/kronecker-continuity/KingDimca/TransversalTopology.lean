import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology
import Mathlib.Topology.Maps.Proper.Basic
import StableTransversal

/-!
# Topology of transversals

This module supports the finite homology argument for the orbit spaces in §2.1.
-/
noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set Metric KroneckerCanonicalStableOrbit

theorem interior_core {σ : Type} [Fintype σ] {S : Set (σ → ℝ)} (ho : IsOpen S)
    {x : σ → ℝ} (hx : x ∈ S) :
    ∃ r e : ℝ, 1 ≤ r ∧ r * e = 1 ∧ x ∈ interior (compactCore S r e) := by
  obtain ⟨a, b, hab, he, z, hz, hn, hd⟩ :=
    exists_feasibleCore ho (show (({x} : Set (σ → ℝ)) ∩ S).Nonempty from ⟨x, rfl, hx⟩)
  have hb : 0 < b := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a by linarith) h]
  have hz' : z = x := hz
  subst z
  refine ⟨2*a, b/2, by linarith, by linarith, ?_⟩
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨min 1 (b/2), by positivity, ?_⟩
  intro w hw
  obtain ⟨h1, h2⟩ := lt_min_iff.mp (mem_ball.mp hw)
  constructor
  · have ht := dist_triangle w x 0
    rw [dist_zero_right, dist_zero_right] at ht
    linarith
  · intro y hy
    rw [dist_comm] at h2
    linarith [hd y hy, dist_triangle x w y]

theorem closed_image_of_local_bounds {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f) (T : Set X)
    (hb : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∃ C : Set X, IsCompact C ∧ T ∩ f ⁻¹' U ⊆ C)
    {D : Set X} (hd : IsClosed D) (hs : D ⊆ closure T) : IsClosed (f '' D) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨U, hu, hyu, C, hc, htc⟩ := hb y
  have hi := ((hc.inter_right hd).image hf).isClosed
  have hny : y ∈ (f '' (C ∩ D))ᶜ := fun h => hy (image_mono inter_subset_right h)
  refine Filter.mem_of_superset (Filter.inter_mem (hu.mem_nhds hyu)
    (hi.isOpen_compl.mem_nhds hny)) ?_
  rintro _ ⟨hu', hn⟩ ⟨x, hx, rfl⟩
  apply hn
  refine ⟨x, ⟨?_, hx⟩, rfl⟩
  have hcl : closure T ⊆ C ∪ (f ⁻¹' U)ᶜ := by
    apply closure_minimal _ (hc.isClosed.union (hu.preimage hf).isClosed_compl)
    intro z hz
    by_cases hm : f z ∈ U
    · exact Or.inl (htc ⟨hz, hm⟩)
    · exact Or.inr hm
  exact (hcl (hs hx)).resolve_right (fun h => h hu')

variable {V A : Type} [Fintype V] [Fintype A] (s t : A → V) (d : V → ℕ) (θ : V → ℤ)
local notation "I" => RealRepresentationEntry s t d
local notation "S" => realStableLocus s t d θ
local notation "R" => realStableOrbitLocus s t d θ
local notation "p" => realProject s t d θ
local notation "T" => (Subtype.val : S → I → ℝ) ⁻¹' stableTransversal s t d θ

theorem transversal_bounds :
    ∀ y : space s t d θ, ∃ U : Set (space s t d θ), IsOpen U ∧ y ∈ U ∧
      ∃ C : Set S, IsCompact C ∧ (T) ∩ (p ⁻¹' U) ⊆ C := by
  intro y
  obtain ⟨x, rfl⟩ := ((project_surjective s t d θ).comp
    (stableRealHomeomorph s t d θ).surjective) y
  obtain ⟨r, e, hr, he, hx⟩ := interior_core (isOpen_realStableLocus s t d θ) x.property
  have hep : 0 < e := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r by linarith) h]
  let U := (Subtype.val : S → I → ℝ) ⁻¹' interior (compactCore S r e)
  have hop : IsOpenMap p :=
    (isOpen_project s t d θ).comp (stableRealHomeomorph s t d θ).isOpenMap
  refine ⟨p '' U, hop _ (isOpen_interior.preimage continuous_subtypeVal), ⟨x, hx, rfl⟩, ?_⟩
  let C := compactCore S (r+1) (e/2)
  have hcs : C ⊆ S := compactCore_subset S _ _ (half_pos hep)
  let j : C → S := fun z => ⟨z.val, hcs z.property⟩
  let : CompactSpace C := isCompact_iff_compactSpace.mp (compactCore_isCompact S _ _)
  refine ⟨range j, isCompact_range (show Continuous j from continuous_subtypeVal.subtype_mk _), ?_⟩
  rintro z ⟨hz, w, hw, hwz⟩
  have hmem : z.val ∈ coordinateSelection
      (relationFiber (reducedRelation S R) z.val) Finset.univ.toList :=
    (Set.ext_iff.mp (coordinateSelectionRelation_fiber Finset.univ.toList
      (reducedRelation S R) z.val) z.val).mp hz
  have hred := coordinateSelection_subset Finset.univ.toList
    (relationFiber (reducedRelation S R) z.val) hmem
  rw [reducedFiber_eq] at hred
  have hfeas : feasibleCore S (relationFiber R z.val) r e :=
    ⟨hr, he, w.val, (realFiber_iff s t d θ z _).mpr ⟨w.property, hwz.symm⟩,
      interior_subset hw⟩
  exact ⟨⟨z.val, hred.2 r e hfeas⟩, rfl⟩

theorem transversal_closed_image {D : Set S} (hd : IsClosed D) (hs : D ⊆ closure (T)) :
    IsClosed (p '' D) := by
  let := stableOrbit_t2Space s t d θ
  have hp : Continuous p :=
    (project_continuous s t d θ).comp (stableRealHomeomorph s t d θ).continuous
  exact closed_image_of_local_bounds hp (T) (transversal_bounds s t d θ) hd hs

def closureProjection : closure (T) → space s t d θ := fun x => p x.val

theorem closureProjection_closed : IsClosedMap (closureProjection s t d θ) := by
  intro D hd
  have hi := (isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap D hd :
    IsClosed ((Subtype.val : closure (T) → S) '' D))
  have hh := transversal_closed_image s t d θ hi (by
    rintro _ ⟨x, _, rfl⟩
    exact x.property)
  rw [image_image] at hh
  exact hh

theorem closureProjection_surjective : Function.Surjective (closureProjection s t d θ) := by
  intro y
  obtain ⟨x, rfl⟩ := ((project_surjective s t d θ).comp
    (stableRealHomeomorph s t d θ).surjective) y
  obtain ⟨z, hz, ht⟩ := (stableTransversal_unique s t d θ x).exists
  obtain ⟨hs, he⟩ := (realFiber_iff s t d θ x z).mp hz
  exact ⟨⟨⟨z, hs⟩, subset_closure ht⟩, he.symm⟩

theorem closureProjection_proper : IsProperMap (closureProjection s t d θ) := by
  let := stableOrbit_t2Space s t d θ
  have hp : Continuous p :=
    (project_continuous s t d θ).comp (stableRealHomeomorph s t d θ).continuous
  have hf : Continuous (closureProjection s t d θ) := hp.comp continuous_subtypeVal
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hf, closureProjection_closed s t d θ, ?_⟩
  intro y
  obtain ⟨U, hu, hy, C, hc, htc⟩ := transversal_bounds s t d θ y
  have hcl : closure (T) ⊆ C ∪ (p ⁻¹' U)ᶜ := by
    apply closure_minimal _ (hc.isClosed.union (hu.preimage hp).isClosed_compl)
    intro z hz
    by_cases hm : p z ∈ U
    · exact Or.inl (htc ⟨hz, hm⟩)
    · exact Or.inr hm
  have hk : IsCompact ((Subtype.val : closure (T) → S) ⁻¹' C) :=
    isClosed_closure.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  apply hk.of_isClosed_subset (isClosed_singleton.preimage hf)
  intro z hz
  change p z.val = y at hz
  exact (hcl z.property).resolve_right (fun h => h (show p z.val ∈ U by rwa [hz]))

theorem closureProjection_quotient : Topology.IsQuotientMap (closureProjection s t d θ) :=
  (closureProjection_closed s t d θ).isQuotientMap
    (closureProjection_proper s t d θ).continuous (closureProjection_surjective s t d θ)

def closureTransversal : Set (I → ℝ) := (Subtype.val : S → I → ℝ) '' closure (T)

theorem closureTransversal_semi :
    TauCeti.IsSemialgebraic (closureTransversal s t d θ) := by
  have h : (Subtype.val : S → I → ℝ) '' (T) = stableTransversal s t d θ := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr (stableTransversal_subset s t d θ)]
  convert (realStableLocus_isSemialgebraic s t d θ).inter
    (stableTransversal_semi s t d θ).closure using 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [closure_subtype, h] at hz
    exact ⟨z.property, hz⟩
  · rintro ⟨hy, hz⟩
    refine ⟨⟨y, hy⟩, ?_, rfl⟩
    rw [closure_subtype, h]
    exact hz

def closureOrbitRelation : Set (I ⊕ I → ℝ) :=
  {w | w ∈ R ∧ w ∘ Sum.inl ∈ closureTransversal s t d θ ∧
    w ∘ Sum.inr ∈ closureTransversal s t d θ}

theorem closureOrbitRelation_semi :
    TauCeti.IsSemialgebraic (closureOrbitRelation s t d θ) := by
  have hk := closureTransversal_semi s t d θ
  exact (realStableOrbitLocus_isSemialgebraic s t d θ).inter
    ((hk.preimage_comp Sum.inl).inter (hk.preimage_comp Sum.inr))

theorem closureOrbitRelation_iff (x y : closure (T)) :
    Sum.elim x.val.val y.val.val ∈ closureOrbitRelation s t d θ ↔
      closureProjection s t d θ x = closureProjection s t d θ y := by
  constructor
  · intro h
    obtain ⟨_, he⟩ := (realFiber_iff s t d θ x.val y.val.val).mp h.1
    exact he
  · intro he
    exact ⟨(realFiber_iff s t d θ x.val y.val.val).mpr ⟨y.val.property, he⟩,
      ⟨x.val, x.property, rfl⟩, ⟨y.val, y.property, rfl⟩⟩

/-- Properness of the first projection of the kernel pair, by restricting
the product of the identity with the proper map to a closed subspace. -/
theorem proper_kernel_fst {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : IsProperMap f) :
    IsProperMap (fun z : {w : X × X // f w.1 = f w.2} => z.val.1) := by
  have hc : IsClosed {w : X × X | f w.1 = f w.2} :=
    isClosed_eq (hf.continuous.comp continuous_fst) (hf.continuous.comp continuous_snd)
  let j : X → X × Y := fun x => (x, f x)
  have hj : Continuous j := continuous_id.prodMk hf.continuous
  apply isProperMap_of_comp_of_t2 (continuous_fst.comp continuous_subtypeVal) hj
  have he : (j ∘ (fun z : {w : X × X // f w.1 = f w.2} => z.val.1)) =
      Prod.map (id : X → X) f ∘ Subtype.val := by
    funext z
    exact Prod.ext rfl z.property
  change IsProperMap (j ∘ (fun z : {w : X × X // f w.1 = f w.2} => z.val.1))
  rw [he]
  exact (isProperMap_id.prodMap hf).comp hc.isClosedEmbedding_subtypeVal.isProperMap

theorem closureOrbitRelation_proper :
    IsProperMap (fun z : {w : closure (T) × closure (T) //
      Sum.elim w.1.val.val w.2.val.val ∈ closureOrbitRelation s t d θ} => z.val.1) := by
  let := stableOrbit_t2Space s t d θ
  have he : (fun w : closure (T) × closure (T) =>
      Sum.elim w.1.val.val w.2.val.val ∈ closureOrbitRelation s t d θ) =
      (fun w => closureProjection s t d θ w.1 = closureProjection s t d θ w.2) :=
    funext fun w => propext (closureOrbitRelation_iff s t d θ w.1 w.2)
  rw [he]
  exact proper_kernel_fst (closureProjection_proper s t d θ)

end KingDimcaExperiment
#print axioms KingDimcaExperiment.interior_core
#print axioms KingDimcaExperiment.closed_image_of_local_bounds
#print axioms KingDimcaExperiment.transversal_bounds
#print axioms KingDimcaExperiment.transversal_closed_image
#print axioms KingDimcaExperiment.closureProjection_closed
#print axioms KingDimcaExperiment.closureProjection_surjective
#print axioms KingDimcaExperiment.closureProjection_proper
#print axioms KingDimcaExperiment.closureProjection_quotient
#print axioms KingDimcaExperiment.closureTransversal_semi
#print axioms KingDimcaExperiment.closureOrbitRelation_semi
#print axioms KingDimcaExperiment.closureOrbitRelation_iff
#print axioms KingDimcaExperiment.proper_kernel_fst
#print axioms KingDimcaExperiment.closureOrbitRelation_proper
