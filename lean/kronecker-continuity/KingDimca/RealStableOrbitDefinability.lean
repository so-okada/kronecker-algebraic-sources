import RealIntertwinerDefinability

/-!
The actual stable orbit relation is first-order definable in real coordinates.
The zero dimension vector is explicit; in every other case a nonzero
intertwiner is an isomorphism by the production stability theorem.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set KroneckerRingQuiverFamilies KroneckerStableOrbitEuler KroneckerFiniteQuiverHom
open scoped KingDimcaExperiment

variable {V A : Type} (s t : A → V) (d : V → ℕ) [Fintype V]

theorem orbitRel_iff_zero_or_nonzeroIntertwiner (θ : V → ℤ)
    (M N : StableFamily s t d θ) :
    orbitRel s t d θ M N ↔ (∀ v, d v = 0) ∨
      ∃ f : VertexMap d ℂ, f ≠ 0 ∧ commutation s t d M.val N.val f = 0 := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    by_cases hd : ∀ v, d v = 0
    · exact Or.inl hd
    · have hn : ∃ v, d v ≠ 0 := by simpa only [not_forall] using hd
      refine Or.inr ⟨fun v => (g v).val, gauge_vertexMap_nonzero d hn g, ?_⟩
      rw [← hg]
      exact gauge_commutes s t d g M.val
  · rintro (hd | ⟨f, hn, hf⟩)
    · refine ⟨1, ?_⟩
      rw [gauge_one]
      funext a i j
      have hi : i.val < 0 := by simpa [hd] using i.isLt
      exact False.elim (Nat.not_lt_zero _ hi)
    · let φ := morphismOfCommutation s t d M.val N.val f hf
      have hφ : φ.map ≠ 0 := morphismOfCommutation_nonzero s t d M.val N.val f hf hn
      exact (complex_orbit_iff_iso s t d M.val N.val).mpr
        ⟨stableIso M.property N.property φ hφ⟩

/-- Membership uses the original orbit predicate on the original stable-family subtype. -/
def realStableOrbitLocus (θ : V → ℤ) : Set (RealPairEntry s t d → ℝ) :=
  {x | ∃ hM : Stable θ (toRepresentation s t d (pairLeft s t d x)),
    ∃ hN : Stable θ (toRepresentation s t d (pairRight s t d x)),
      orbitRel s t d θ ⟨pairLeft s t d x, hM⟩ ⟨pairRight s t d x, hN⟩}

theorem mem_realStableOrbitLocus_iff (θ : V → ℤ) (x : RealPairEntry s t d → ℝ) :
    x ∈ realStableOrbitLocus s t d θ ↔
      Stable θ (toRepresentation s t d (pairLeft s t d x)) ∧
      Stable θ (toRepresentation s t d (pairRight s t d x)) ∧
      ((∀ v, d v = 0) ∨ x ∈ realIntertwinerLocus s t d) := by
  constructor
  · rintro ⟨hM, hN, h⟩
    exact ⟨hM, hN, (orbitRel_iff_zero_or_nonzeroIntertwiner s t d θ
      ⟨pairLeft s t d x, hM⟩ ⟨pairRight s t d x, hN⟩).mp h⟩
  · rintro ⟨hM, hN, h⟩
    exact ⟨hM, hN, (orbitRel_iff_zero_or_nonzeroIntertwiner s t d θ
      ⟨pairLeft s t d x, hM⟩ ⟨pairRight s t d x, hN⟩).mpr h⟩

variable [Fintype A]

/-- Definability of the exact stable relation, including an empty vertex type. -/
theorem realStableOrbitLocus_definable (θ : V → ℤ) :
    (Set.univ : Set ℝ).Definable FirstOrder.Language.ring (realStableOrbitLocus s t d θ) := by
  classical
  let L : Set (RealPairEntry s t d → ℝ) :=
    (fun x => x ∘ Sum.inl) ⁻¹' realStableLocus s t d θ
  let R : Set (RealPairEntry s t d → ℝ) :=
    (fun x => x ∘ Sum.inr) ⁻¹' realStableLocus s t d θ
  have hL : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring L :=
    (realStableLocus_definable s t d θ).preimage_comp Sum.inl
  have hR : (Set.univ : Set ℝ).Definable FirstOrder.Language.ring R :=
    (realStableLocus_definable s t d θ).preimage_comp Sum.inr
  by_cases hd : ∀ v, d v = 0
  · have heq : realStableOrbitLocus s t d θ = L ∩ R := by
      ext x
      rw [mem_realStableOrbitLocus_iff]
      simp [L, R, realStableLocus, pairLeft, pairRight, hd]
    rw [heq]
    exact hL.inter hR
  · have heq : realStableOrbitLocus s t d θ = (L ∩ R) ∩ realIntertwinerLocus s t d := by
      ext x
      rw [mem_realStableOrbitLocus_iff]
      simp [L, R, realStableLocus, pairLeft, pairRight, hd, and_assoc]
    rw [heq]
    exact (hL.inter hR).inter (realIntertwinerLocus_definable s t d)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.orbitRel_iff_zero_or_nonzeroIntertwiner
#print axioms KingDimcaExperiment.realStableOrbitLocus_definable
