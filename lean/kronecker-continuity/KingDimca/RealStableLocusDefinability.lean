import RealMatrixWitnessDefinability
import StableLocusOpen

/-!
The production stability predicate, expressed in finite real coordinates, is
first-order definable in the real-ring structure. Bad dimension vectors form
a finite index type; their matrix-witness projections are excluded. The real
coordinate change also preserves the production topology.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open scoped KingDimcaExperiment

open Set KroneckerRingQuiverFamilies KroneckerFiniteQuiverHom

variable {V A : Type} (s t : A → V) (d : V → ℕ)

theorem continuous_decodeRepresentation : Continuous (decodeRepresentation s t d) := by
  have heq : decodeRepresentation s t d =
      (fun x a i j => (x (⟨a, i, j⟩, false) : ℂ) +
        (x (⟨a, i, j⟩, true) : ℂ) * Complex.I) := by
    funext x a i j
    apply Complex.ext <;> simp [decodeRepresentation, decodeComplex]
  rw [heq]
  fun_prop

theorem continuous_encodeRepresentation : Continuous (encodeRepresentation s t d) := by
  apply continuous_pi
  intro i
  rcases i with ⟨⟨a, i, j⟩, b⟩
  cases b <;> simp only [encodeRepresentation, encodeComplex, Bool.false_eq_true,
    ite_false, ite_true] <;> fun_prop

/-- The actual matrix family topology agrees with the explicit finite real coordinates. -/
def representationRealHomeomorph : (RealRepresentationEntry s t d → ℝ) ≃ₜ Family s t d ℂ where
  toFun := decodeRepresentation s t d
  invFun := encodeRepresentation s t d
  left_inv := encodeRepresentation_decodeRepresentation s t d
  right_inv := decodeRepresentation_encodeRepresentation s t d
  continuous_toFun := continuous_decodeRepresentation s t d
  continuous_invFun := continuous_encodeRepresentation s t d

variable [Fintype V] [Fintype A]

def realStableLocus (θ : V → ℤ) : Set (RealRepresentationEntry s t d → ℝ) :=
  {x | Stable θ (toRepresentation s t d (decodeRepresentation s t d x))}

/-- Quantifiers are genuine first-order quantifiers, not an assumed elimination procedure. -/
theorem realStableLocus_definable (θ : V → ℤ) :
    (Set.univ : Set ℝ).Definable FirstOrder.Language.ring (realStableLocus s t d θ) := by
  classical
  by_cases hb : (∑ v, θ v * (d v : ℤ)) = 0
  · let Bad := {e : (∀ v, Fin (d v + 1)) //
      0 < ∑ v, (e v).val ∧ (∑ v, (e v).val) < ∑ v, d v ∧
        0 ≤ ∑ v, θ v * ((e v).val : ℤ)}
    have heq : realStableLocus s t d θ =
        ⋂ e : Bad, {x : RealRepresentationEntry s t d → ℝ |
          Nonempty (SubrepresentationMatrices s t d (decodeRepresentation s t d x)
            (fun v => (e.val v).val))}ᶜ := by
      ext x
      simp only [realStableLocus, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
      constructor
      · intro h e hw
        obtain ⟨W⟩ := hw
        have h' := (stable_iff_matrixWitness s t d (decodeRepresentation s t d x) θ).mp h
        exact (not_lt_of_ge e.property.2.2)
          (h'.2 e.val W e.property.1 e.property.2.1)
      · intro h
        apply (stable_iff_matrixWitness s t d (decodeRepresentation s t d x) θ).mpr
        refine ⟨hb, ?_⟩
        intro e W hn hp
        by_contra hw
        let bad : Bad := ⟨e, hn, hp, le_of_not_gt hw⟩
        exact h bad ⟨W⟩
    rw [heq]
    exact Set.definable_iInter_of_finite fun e =>
      (subrepresentationMatrices_definable s t d (fun v => (e.val v).val)).compl
  · have heq : realStableLocus s t d θ = ∅ := by
      ext x
      simp only [realStableLocus, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hb h.1
    rw [heq]
    exact Set.definable_empty

omit [Fintype A] in
theorem isOpen_realStableLocus (θ : V → ℤ) : IsOpen (realStableLocus s t d θ) :=
  (isOpen_stableLocus s t d θ).preimage (continuous_decodeRepresentation s t d)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.representationRealHomeomorph
#print axioms KingDimcaExperiment.realStableLocus_definable
#print axioms KingDimcaExperiment.isOpen_realStableLocus
