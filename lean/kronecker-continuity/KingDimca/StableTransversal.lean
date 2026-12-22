import ParametricCore

/-!
# Transversals to stable orbits

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set KroneckerCanonicalStableOrbit
variable {V A : Type} [Fintype V] [Fintype A] (s t : A → V) (d : V → ℕ) (θ : V → ℤ)
local notation "I" => RealRepresentationEntry s t d
local notation "S" => realStableLocus s t d θ
local notation "R" => realStableOrbitLocus s t d θ
local notation "Q" => reducedRelation S R

def realProject : S → space s t d θ :=
  project s t d θ ∘ stableRealHomeomorph s t d θ
local notation "p" => realProject s t d θ

theorem realFiber_iff (x : S) (y : I → ℝ) :
    y ∈ relationFiber R x.val ↔ ∃ hy : y ∈ S, p x = p ⟨y, hy⟩ := by
  constructor
  · rintro ⟨_, hy, h⟩
    exact ⟨hy, (project_eq_iff s t d θ _ _).mpr h⟩
  · rintro ⟨hy, h⟩
    exact ⟨x.property, hy, (project_eq_iff s t d θ _ _).mp h⟩

theorem reducedFiber_eq (x : S) :
    relationFiber Q x.val = relationFiber R x.val ∩ orbitCore S (relationFiber R x.val) := rfl

theorem reducedFiber_properties (x : S) :
    IsCompact (relationFiber Q x.val) ∧ (relationFiber Q x.val).Nonempty := by
  rw [reducedFiber_eq]
  have hf : (relationFiber R x.val ∩ S).Nonempty :=
    ⟨x.val, (realFiber_iff s t d θ x _).mpr ⟨x.property, rfl⟩, x.property⟩
  have ho := isOpen_realStableLocus s t d θ
  obtain ⟨hc, hs⟩ := orbitCore_compact_subset ho hf
  refine ⟨?_, orbitCore_meets ho hf⟩
  let := stableOrbit_t2Space s t d θ
  have hp : Continuous p :=
    (project_continuous s t d θ).comp (stableRealHomeomorph s t d θ).continuous
  have h := compact_fiber_of_closed_relation hc hs (fun u v => p u = p v)
    (isClosed_eq (hp.comp continuous_fst) (hp.comp continuous_snd)) x
  convert h using 1
  ext y
  rw [mem_inter_iff, realFiber_iff]
  exact ⟨fun ⟨⟨_, he⟩, hy⟩ => ⟨hy, he⟩, fun ⟨hy, he⟩ => ⟨⟨hs hy, he⟩, hy⟩⟩

def stableTransversal : Set (I → ℝ) :=
  {y | Sum.elim y y ∈ coordinateSelectionRelation Q (Finset.univ.toList)}

theorem stableTransversal_semi : TauCeti.IsSemialgebraic (stableTransversal s t d θ) := by
  have h := coordinateSelectionRelation_isSemialgebraic (Finset.univ.toList)
    (reducedRelation_semi (realStableLocus_isSemialgebraic s t d θ)
      (realStableOrbitLocus_isSemialgebraic s t d θ))
  convert h.preimage_comp (Sum.elim id id) using 1
  ext y
  have he : y ∘ Sum.elim id id = Sum.elim y y := by
    funext i
    cases i <;> rfl
  exact Iff.of_eq (congrArg (fun z => z ∈ coordinateSelectionRelation Q Finset.univ.toList) he.symm)

theorem stableTransversal_unique (x : S) :
    ∃! y : I → ℝ, y ∈ relationFiber R x.val ∧ y ∈ stableTransversal s t d θ := by
  let l : List I := Finset.univ.toList
  have hall : ∀ i : I, i ∈ l := by simp [l]
  obtain ⟨hc, hn⟩ := reducedFiber_properties s t d θ x
  have he (y : I → ℝ) : (y ∈ relationFiber R x.val ∧ y ∈ stableTransversal s t d θ) ↔
      y ∈ coordinateSelection (relationFiber Q x.val) l := by
    by_cases hy : y ∈ relationFiber R x.val
    · obtain ⟨hys, hxy⟩ := (realFiber_iff s t d θ x y).mp hy
      let z : S := ⟨y, hys⟩
      have heq : relationFiber R x.val = relationFiber R z.val := by
        ext w
        rw [realFiber_iff, realFiber_iff, show p x = p z from hxy]
      have hq : relationFiber Q x.val = relationFiber Q z.val := by
        rw [reducedFiber_eq, reducedFiber_eq, heq]
      rw [and_iff_right hy, hq]
      exact Set.ext_iff.mp (coordinateSelectionRelation_fiber l Q z.val) y
    · exact iff_of_false (fun h => hy h.1) (fun h => hy ((coordinateSelection_subset l
        (relationFiber Q x.val) h).1))
  simp_rw [he]
  exact coordinateSelection_unique l hall _ hc hn

theorem stableTransversal_subset : stableTransversal s t d θ ⊆ S := by
  intro y hy
  have h := (Set.ext_iff.mp (coordinateSelectionRelation_fiber Finset.univ.toList Q y) y).mp hy
  have hq := coordinateSelection_subset Finset.univ.toList (relationFiber Q y) h
  exact hq.1.choose

def orbitRepresentative (x : S) : I → ℝ :=
  (stableTransversal_unique s t d θ x).exists.choose

theorem orbitRepresentative_spec (x : S) :
    orbitRepresentative s t d θ x ∈ relationFiber R x.val ∧
    orbitRepresentative s t d θ x ∈ stableTransversal s t d θ :=
  (stableTransversal_unique s t d θ x).exists.choose_spec

theorem orbitRepresentative_eq_iff (x z : S) :
    orbitRepresentative s t d θ x = orbitRepresentative s t d θ z ↔ p x = p z := by
  obtain ⟨hx, ht⟩ := orbitRepresentative_spec s t d θ x
  obtain ⟨hz, hu⟩ := orbitRepresentative_spec s t d θ z
  obtain ⟨hs, he⟩ := (realFiber_iff s t d θ z _).mp hz
  constructor
  · intro h
    rw [h] at hx
    obtain ⟨_, ha⟩ := (realFiber_iff s t d θ x _).mp hx
    exact ha.trans he.symm
  · intro h
    exact (stableTransversal_unique s t d θ x).unique ⟨hx, ht⟩
      ⟨(realFiber_iff s t d θ x _).mpr ⟨hs, h.trans he⟩, hu⟩

theorem orbitRepresentative_graph :
    TauCeti.IsSemialgebraic {w : I ⊕ I → ℝ | ∃ hx : w ∘ Sum.inl ∈ S,
      orbitRepresentative s t d θ ⟨w ∘ Sum.inl, hx⟩ = w ∘ Sum.inr} := by
  convert (realStableOrbitLocus_isSemialgebraic s t d θ).inter
    ((stableTransversal_semi s t d θ).preimage_comp Sum.inr) using 1
  ext w
  have hw : Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) = w := by
    funext i
    cases i <;> rfl
  constructor
  · rintro ⟨hx, h⟩
    have ha := orbitRepresentative_spec s t d θ ⟨w ∘ Sum.inl, hx⟩
    rw [h] at ha
    exact ⟨hw ▸ (show Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) ∈ R from ha.1), ha.2⟩
  · rintro ⟨hr, ht⟩
    let x : S := ⟨w ∘ Sum.inl, hr.choose⟩
    refine ⟨x.property, (stableTransversal_unique s t d θ x).unique
      (orbitRepresentative_spec s t d θ x) ⟨?_, ht⟩⟩
    change Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) ∈ R
    rwa [hw]
end KingDimcaExperiment
#print axioms KingDimcaExperiment.reducedFiber_properties
#print axioms KingDimcaExperiment.stableTransversal_semi
#print axioms KingDimcaExperiment.stableTransversal_unique
#print axioms KingDimcaExperiment.stableTransversal_subset
#print axioms KingDimcaExperiment.orbitRepresentative_eq_iff
#print axioms KingDimcaExperiment.orbitRepresentative_graph
