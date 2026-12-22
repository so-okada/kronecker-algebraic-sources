import ColoredPatches

/-! Section 2.1. Finite rational singular homology of stable orbit spaces.
Product coordinates outside a ball reduce the proof to compact semialgebraic
domination. Compare Dimca, Chapter 1, (6.9)–(6.10). The proof dependencies on
Tau Ceti and DifferentialGeometry are detailed in ../../KING-DIMCA.md. -/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set Metric Filter Topology TauCeti

variable {J : Type} [Fintype J] {K : Set (J → ℝ)}

open KroneckerOrdinarySingularEuler

/-- Choose the mesh after fixing the number of colors. Induct backwards
on the required displacement bound so earlier movements fit inside every
later contraction domain. -/
theorem process_colors (hk : IsCompact K) (hs : IsSemialgebraic K)
    (s : Finset (J → Fin 4)) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (ι : Type) [Fintype ι] (c : ι → J → Fin 4) (p : ι → K) (τ : ι → C(J → ℝ, unitInterval)),
        (∀ i x, τ i x ≠ 1 → dist x (p i).val < ρ) →
        (∀ i j x, c i = c j → τ i x ≠ 1 → τ j x ≠ 1 → i = j) →
        Processing K ε {x | ∃ i, c i ∈ s ∧ ∀ᶠ z in 𝓝 x, τ i z = 0} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    refine ⟨ε, he, ?_⟩
    intro ι inst c p τ _ _
    refine ⟨ContinuousMap.id _, ContinuousMap.id _, fun _ => rfl, ContinuousMap.Homotopic.refl _,
      fun x _ => ?_, ?_⟩
    · simpa using he
    · rintro x _ ⟨i, hi, _⟩
      exact (Finset.notMem_empty _ hi).elim
  | @insert a s _ ih =>
    intro ε he
    obtain ⟨r, hr, ctr⟩ := uniform_patch_contraction hk hs (show 0 < ε / 2 by linarith)
    let δ := min (r / 2) (ε / 2)
    have hd : 0 < δ := lt_min (by linarith) (by linarith)
    have dr : 2 * δ ≤ r := by linarith [show δ ≤ r / 2 from min_le_left _ _]
    obtain ⟨u, hu, prev⟩ := ih δ hd
    refine ⟨min u δ, lt_min hu hd, ?_⟩
    intro ι inst c p τ loc dis
    have old := prev ι c p τ (fun i x h => (lt_min_iff.mp (loc i x h)).1) dis
    choose h h0 h1 move using fun i => ctr (p i).val (p i).property
    obtain ⟨H, hH, bd, hit⟩ := patch_step c a p τ
      (δ := δ) (ε := ε) (fun i x hi => (lt_min_iff.mp (loc i x hi)).2) dis h h0 h1
      (fun i y hy near => move i y hy (near.trans_le dr)) (min_le_right _ _)
    let B := {x | ∃ i, c i = a ∧ ∀ᶠ z in 𝓝 x, τ i z = 0}
    have eq : {x | ∃ i, c i ∈ insert a s ∧ ∀ᶠ z in 𝓝 x, τ i z = 0} =
        {x | ∃ i, c i ∈ s ∧ ∀ᶠ z in 𝓝 x, τ i z = 0} ∪ B := by
      ext x
      simp only [B, mem_union, mem_ofPred_eq, Finset.mem_insert, or_and_right, exists_or]
      exact or_comm
    rw [eq]
    apply process_more old H hH bd
    rintro x ⟨i, hi, hx⟩
    filter_upwards [hx] with z hz
    exact hit i hi z hz

/-- On a neighborhood of the entire compactum the final ambient map
lands in K. Its restriction to K is homotopic to the identity. -/
theorem compact_semialgebraic_domination (hk : IsCompact K) (hs : IsSemialgebraic K) :
    ∃ U : Set (J → ℝ), IsOpen U ∧ ∃ h : K ⊆ U, ∃ g : C(↥U, ↥K),
      ContinuousMap.Homotopic (g.comp ⟨fun x : K => ⟨x.val, h x.property⟩,
        continuous_subtypeVal.subtype_mk _⟩) (ContinuousMap.id K) := by
  classical
  obtain ⟨ρ, hρ, data⟩ := process_colors hk hs Finset.univ 1 zero_lt_one
  obtain ⟨ι, inst, c, p, τ, cover, loc, dis⟩ := colored_patches hk hρ
  obtain ⟨g, f, eq, hom, _, good⟩ := data ι c p τ loc dis
  let U := interior (g ⁻¹' K)
  have sub : K ⊆ U := by
    intro x hx
    obtain ⟨i, hi⟩ := cover x hx
    exact mem_interior_iff_mem_nhds.mpr (good x hx ⟨i, Finset.mem_univ _, hi⟩)
  let r : C(↥U, ↥K) := ⟨fun y => ⟨g y.val, show y.val ∈ g ⁻¹' K from interior_subset y.property⟩,
    (g.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  refine ⟨U, isOpen_interior, sub, r, ?_⟩
  let j : C(↥K, ↥U) := ⟨fun x => ⟨x.val, sub x.property⟩, continuous_subtypeVal.subtype_mk _⟩
  have he : r.comp j = f := ContinuousMap.ext fun x => Subtype.ext (eq x).symm
  change ContinuousMap.Homotopic (r.comp j) _
  rw [he]
  exact hom

theorem compact_semialgebraic_admissible (hk : IsCompact K) (hs : IsSemialgebraic K) :
    Admissible (TopCat.of K) := by
  obtain ⟨U, ho, sub, r, hom⟩ := compact_semialgebraic_domination hk hs
  let j : C(↥K, ↥U) := ⟨fun x => ⟨x.val, sub x.property⟩, continuous_subtypeVal.subtype_mk _⟩
  exact admissible_of_compact_compression (X := TopCat.of K) hk ho sub j
    (fun x => x.property) r hom

/-- Compress the norm end onto the compact ball core. -/
theorem closed_model_admissible (hc : IsClosed K) (hs : IsSemialgebraic K) :
    Admissible (TopCat.of K) := by
  obtain ⟨R, _, F, tF, e, hp⟩ := norm_product_above hs 0
  let h : C(↥K, ℝ) := ⟨fun x => ‖x.val‖, continuous_subtypeVal.norm⟩
  obtain ⟨c, hom, bd, _⟩ := compress_product_end h R e hp
  let A := K ∩ closedBall 0 R
  have hk : IsCompact A := (isCompact_closedBall (0 : J → ℝ) R).inter_left hc
  have sub (x : K) : (c x).val ∈ A :=
    ⟨(c x).property, mem_closedBall.mpr (by rw [dist_zero_right]; exact bd x)⟩
  let f : C(↥K, ↥A) := ⟨fun x => ⟨(c x).val, sub x⟩,
    (continuous_subtypeVal.comp c.continuous).subtype_mk _⟩
  let g : C(↥A, ↥K) := ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtypeVal.subtype_mk _⟩
  exact admissible_of_domination (X := TopCat.of K) (Y := TopCat.of A) f g hom
    (compact_semialgebraic_admissible hk (semialgebraic_ball_core hs R))

/-- The actual stable orbit quotient supplies the required realization. -/
theorem stable_quotient_realization (D : KroneckerPublishedModuli.Datum) :
    Nonempty (KroneckerScopedRealization.Realization D) := by
  obtain ⟨J, hj, Y, hy, hs, ⟨e⟩⟩ :=
    semialgebraic_quotient D.source D.target D.dimension D.weight
  let u : KroneckerPublishedModuli.canonical D ≃ₜ Y := e
  exact ⟨{ space := KroneckerPublishedModuli.canonical D
           presentation := KroneckerScopedCanonicalGeometry.canonicalPresentation D
           admissible := admissible_of_homotopyEquiv (Y := TopCat.of Y) u.toHomotopyEquiv
             (closed_model_admissible hy hs) }⟩

open KroneckerPublishedModuli KroneckerScopedRealization in
/-- Specialize to the hypotheses of the production declaration. -/
theorem king_dimca_realization (D : Datum) :
    Acyclic D → Balanced D → Nonempty (Realization D) :=
  fun _ _ => stable_quotient_realization D

end KingDimcaExperiment

#print axioms KingDimcaExperiment.process_colors
#print axioms KingDimcaExperiment.compact_semialgebraic_domination
#print axioms KingDimcaExperiment.compact_semialgebraic_admissible
#print axioms KingDimcaExperiment.closed_model_admissible
#print axioms KingDimcaExperiment.stable_quotient_realization
#print axioms KingDimcaExperiment.king_dimca_realization
