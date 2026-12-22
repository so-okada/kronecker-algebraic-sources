import EndCompression

/-!
# Collars on compact sets

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment

open Set Topology KroneckerOrdinarySingularEuler

/-- Compact families of arcs may coincide at time zero. Points of the
interior of K need not occur in the family at all. -/
theorem retract_from_compact_arcs {E F : Type} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace F] [CompactSpace F] {K : Set E} (hk : IsCompact K)
    (q : C(F × unitInterval, E)) (hzero : ∀ z, q z ∈ K ↔ z.2 = 0)
    (hi : ∀ z w, q z = q w → z.2 ≠ 0 → z = w)
    (hc : K ⊆ interior (K ∪ range q)) :
    ∃ U : Set E, IsOpen U ∧ ∃ h : K ⊆ U, ∃ g : C(U, K), ∀ x : K, g ⟨x.val, h x.property⟩ = x := by
  classical
  let V := K ∪ range q
  let p : C(F × unitInterval, K) :=
    ⟨fun z => ⟨q (z.1, 0), (hzero _).mpr rfl⟩, by fun_prop⟩
  have lift (x : V) : ∃ y : K, (∀ h : x.val ∈ K, y = ⟨x.val, h⟩) ∧
      ∀ z, q z = x.val → y = p z := by
    by_cases hx : x.val ∈ K
    · refine ⟨⟨x.val, hx⟩, fun _ => rfl, ?_⟩
      intro z hz
      have ht := (hzero z).mp (hz.symm ▸ hx)
      apply Subtype.ext
      exact hz.symm.trans (congrArg q (Prod.ext rfl ht))
    · obtain ⟨w, hw⟩ := Or.resolve_left x.property hx
      refine ⟨p w, fun h => (hx h).elim, ?_⟩
      intro z hz
      exact congrArg p (hi w z (hw.trans hz.symm) (fun ht => hx (hw ▸ (hzero w).mpr ht)))
  choose r hr using lift
  have cr : Continuous r := by
    apply continuous_iff_isClosed.mpr
    intro S hs
    have eq : r ⁻¹' S = Subtype.val ⁻¹' (Subtype.val '' S ∪ q '' (p ⁻¹' S)) := by
      ext x
      constructor
      · intro hx
        rcases x.property with h | ⟨z, hz⟩
        · exact Or.inl ⟨r x, hx, congrArg Subtype.val ((hr x).1 h)⟩
        · exact Or.inr ⟨z, show p z ∈ S from (hr x).2 z hz ▸ (show r x ∈ S from hx), hz⟩
      · rintro (⟨y, hy, he⟩ | ⟨z, hz, he⟩)
        · have h : x.val ∈ K := he ▸ y.property
          have eq' : r x = y := ((hr x).1 h).trans (Subtype.ext he.symm)
          exact show r x ∈ S from eq'.symm ▸ hy
        · exact show r x ∈ S from ((hr x).2 z he).symm ▸ (show p z ∈ S from hz)
    rw [eq]
    exact ((hk.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hs).union
      (((hs.preimage p.continuous).isCompact.image q.continuous).isClosed)).preimage
        continuous_subtypeVal
  let j : interior V → V := fun x => ⟨x.val, interior_subset x.property⟩
  have cj : Continuous j := continuous_subtypeVal.subtype_mk _
  exact ⟨interior V, isOpen_interior, hc, ⟨r ∘ j, cr.comp cj⟩,
    fun x => (hr (j ⟨x.val, hc x.property⟩)).1 x.property⟩

def CompactSemialgebraicArcs : Prop :=
  ∀ (J : Type) [Fintype J] (K : Set (J → ℝ)), IsCompact K → TauCeti.IsSemialgebraic K →
    ∃ F : Type, ∃ _ : TopologicalSpace F, ∃ _ : CompactSpace F,
    ∃ q : C(F × unitInterval, J → ℝ), (∀ z, q z ∈ K ↔ z.2 = 0) ∧
      (∀ z w, q z = q w → z.2 ≠ 0 → z = w) ∧ K ⊆ interior (K ∪ range q)

def SemialgebraicProductEnds : Prop :=
  ∀ (J : Type) [Fintype J] (Y : Set (J → ℝ)), IsClosed Y → TauCeti.IsSemialgebraic Y →
    ∃ R : ℝ, ∃ F : Type, ∃ _ : TopologicalSpace F,
    ∃ e : {x : Y // R ≤ ‖x.val‖} ≃ₜ F × Ici R, ∀ x, (e x).2.val = ‖x.val.val‖

open MvPolynomial in
theorem semialgebraic_ball_core {J : Type} [Fintype J] {Y : Set (J → ℝ)}
    (hs : TauCeti.IsSemialgebraic Y) (R : ℝ) :
    TauCeti.IsSemialgebraic (Y ∩ Metric.closedBall 0 R) := by
  apply hs.inter
  have hb := TauCeti.isSemialgebraic_setOf_dist_eval_le
    (fun i : J => (X i : MvPolynomial J ℝ)) (fun _ => C 0) (C R)
  convert hb using 1
  ext x
  simp [Metric.mem_closedBall, ← Pi.zero_def]

theorem admissible_of_arcs_and_ends (ha : CompactSemialgebraicArcs)
    (he : SemialgebraicProductEnds) {J : Type} [Fintype J] {Y : Set (J → ℝ)}
    (hy : IsClosed Y) (hs : TauCeti.IsSemialgebraic Y) : Admissible (TopCat.of Y) := by
  obtain ⟨R, F, tF, e, hp⟩ := he J Y hy hs
  let K := Y ∩ Metric.closedBall 0 R
  have hk : IsCompact K := (isCompact_closedBall (0 : J → ℝ) R).inter_left hy
  obtain ⟨G, tG, cG, q, hz, hi, hc⟩ := ha J K hk (semialgebraic_ball_core hs R)
  obtain ⟨U, ho, hu, g, hg⟩ := retract_from_compact_arcs hk q hz hi hc
  let j : C(K, Y) := ⟨fun x => ⟨x.val, x.property.1⟩, continuous_subtypeVal.subtype_mk _⟩
  apply closed_product_end_admissible hy R e hp ho hu (j.comp g)
  intro x hx
  exact congrArg Subtype.val (hg ⟨x.val, hx⟩)

theorem realization_of_arcs_and_ends (ha : CompactSemialgebraicArcs)
    (he : SemialgebraicProductEnds)
    (D : KroneckerPublishedModuli.Datum) :
    Nonempty (KroneckerScopedRealization.Realization D) := by
  obtain ⟨J, hj, Y, hy, hs, ⟨e⟩⟩ :=
    semialgebraic_quotient D.source D.target D.dimension D.weight
  let u : KroneckerPublishedModuli.canonical D ≃ₜ Y := e
  exact ⟨{ space := KroneckerPublishedModuli.canonical D
           presentation := KroneckerScopedCanonicalGeometry.canonicalPresentation D
           admissible := admissible_of_homotopyEquiv (Y := TopCat.of Y) u.toHomotopyEquiv
             (admissible_of_arcs_and_ends ha he hy hs) }⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.retract_from_compact_arcs
#print axioms KingDimcaExperiment.semialgebraic_ball_core
#print axioms KingDimcaExperiment.admissible_of_arcs_and_ends
#print axioms KingDimcaExperiment.realization_of_arcs_and_ends
