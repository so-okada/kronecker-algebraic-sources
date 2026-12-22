import RealMatrixWitnessCoordinates

/-!
The exact subrepresentation-witness incidence relation is defined by finitely
many real polynomial equations. Existential projection gives first-order
real-ring definability of its representation locus. No quantifier-elimination
theorem is assumed or declared.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open scoped KingDimcaExperiment

open Set KroneckerRingQuiverFamilies
open RealPolynomialComplex

variable {V A : Type} (s t : A → V) (d e : V → ℕ)

def representationPolynomial (a : A) (i : Fin (d (t a))) (j : Fin (d (s a))) :
    RealPolynomialComplex (JointWitnessEntry s t d e) :=
  coord (Sum.inl (⟨a, i, j⟩, false)) (Sum.inl (⟨a, i, j⟩, true))

def inclusionPolynomial (v : V) (i : Fin (d v)) (j : Fin (e v)) :
    RealPolynomialComplex (JointWitnessEntry s t d e) :=
  coord (Sum.inr (Sum.inl ⟨v, i, j⟩, false))
    (Sum.inr (Sum.inl ⟨v, i, j⟩, true))

def retractionPolynomial (v : V) (i : Fin (e v)) (j : Fin (d v)) :
    RealPolynomialComplex (JointWitnessEntry s t d e) :=
  coord (Sum.inr (Sum.inr (Sum.inl ⟨v, i, j⟩), false))
    (Sum.inr (Sum.inr (Sum.inl ⟨v, i, j⟩), true))

def witnessArrowPolynomial (a : A) (i : Fin (e (t a))) (j : Fin (e (s a))) :
    RealPolynomialComplex (JointWitnessEntry s t d e) :=
  coord (Sum.inr (Sum.inr (Sum.inr ⟨a, i, j⟩), false))
    (Sum.inr (Sum.inr (Sum.inr ⟨a, i, j⟩), true))

def leftInversePolynomial (v : V) (i j : Fin (e v)) :
    RealPolynomialComplex (JointWitnessEntry s t d e) :=
  sub (sum (fun k : Fin (d v) =>
    mul (retractionPolynomial s t d e v i k) (inclusionPolynomial s t d e v k j)))
    (const (if i = j then 1 else 0))

def invariantPolynomial (a : A) (i : Fin (d (t a))) (j : Fin (e (s a))) :
    RealPolynomialComplex (JointWitnessEntry s t d e) :=
  sub (sum (fun k : Fin (d (s a)) =>
    mul (representationPolynomial s t d e a i k)
      (inclusionPolynomial s t d e (s a) k j)))
    (sum (fun k : Fin (e (t a)) =>
      mul (inclusionPolynomial s t d e (t a) i k)
        (witnessArrowPolynomial s t d e a k j)))

theorem eval_leftInversePolynomial (x : RealRepresentationEntry s t d → ℝ)
    (w : RealWitnessEntry s t d e → ℝ) (v : V) (i j : Fin (e v)) :
    (leftInversePolynomial s t d e v i j).eval (Sum.elim x w) =
      (witnessRetraction s t d e w v * witnessInclusion s t d e w v) i j -
        (1 : Matrix (Fin (e v)) (Fin (e v)) ℂ) i j := by
  simp [leftInversePolynomial, retractionPolynomial, inclusionPolynomial,
    witnessRetraction, witnessInclusion, decodeComplex, Matrix.mul_apply, Matrix.one_apply]

theorem eval_invariantPolynomial (x : RealRepresentationEntry s t d → ℝ)
    (w : RealWitnessEntry s t d e → ℝ) (a : A)
    (i : Fin (d (t a))) (j : Fin (e (s a))) :
    (invariantPolynomial s t d e a i j).eval (Sum.elim x w) =
      (decodeRepresentation s t d x a * witnessInclusion s t d e w (s a)) i j -
        (witnessInclusion s t d e w (t a) * witnessArrow s t d e w a) i j := by
  simp [invariantPolynomial, representationPolynomial, inclusionPolynomial,
    witnessArrowPolynomial, decodeRepresentation, witnessInclusion, witnessArrow,
    decodeComplex, Matrix.mul_apply]

def polynomialWitnessLocus : Set (JointWitnessEntry s t d e → ℝ) :=
  {z | (∀ v i j, (leftInversePolynomial s t d e v i j).eval z = 0) ∧
    (∀ a i j, (invariantPolynomial s t d e a i j).eval z = 0)}

theorem mem_polynomialWitnessLocus_iff (x : RealRepresentationEntry s t d → ℝ)
    (w : RealWitnessEntry s t d e → ℝ) :
    Sum.elim x w ∈ polynomialWitnessLocus s t d e ↔
      realMatrixWitnessEquations s t d e x w := by
  simp only [polynomialWitnessLocus, mem_ofPred_eq, eval_leftInversePolynomial,
    eval_invariantPolynomial, sub_eq_zero, realMatrixWitnessEquations]
  constructor
  · rintro ⟨hl, hi⟩
    exact ⟨fun v => Matrix.ext (hl v), fun a => Matrix.ext (hi a)⟩
  · rintro ⟨hl, hi⟩
    exact ⟨fun v i j => congrFun (congrFun (hl v) i) j,
      fun a i j => congrFun (congrFun (hi a) i) j⟩

variable [Fintype V] [Fintype A]

/-- The joint incidence relation is a finite conjunction of real polynomial equations. -/
theorem polynomialWitnessLocus_definable :
    (Set.univ : Set ℝ).Definable FirstOrder.Language.ring (polynomialWitnessLocus s t d e) := by
  have heq : polynomialWitnessLocus s t d e =
      (⋂ v, ⋂ i, ⋂ j, {z | (leftInversePolynomial s t d e v i j).eval z = 0}) ∩
      (⋂ a, ⋂ i, ⋂ j, {z | (invariantPolynomial s t d e a i j).eval z = 0}) := by
    ext z
    simp [polynomialWitnessLocus]
  rw [heq]
  exact (Set.definable_iInter_of_finite fun v => Set.definable_iInter_of_finite fun i =>
    Set.definable_iInter_of_finite fun j => (leftInversePolynomial s t d e v i j).zero_definable).inter
    (Set.definable_iInter_of_finite fun a => Set.definable_iInter_of_finite fun i =>
      Set.definable_iInter_of_finite fun j => (invariantPolynomial s t d e a i j).zero_definable)

/-- Projection is implemented by actual first-order existential quantifiers. -/
theorem realMatrixWitness_definable :
    (Set.univ : Set ℝ).Definable FirstOrder.Language.ring
      {x : RealRepresentationEntry s t d → ℝ | ∃ w, realMatrixWitnessEquations s t d e x w} := by
  have h := (polynomialWitnessLocus_definable s t d e).exists_of_finite
  simpa only [mem_polynomialWitnessLocus_iff] using h

/-- Definability concerns the original matrix-witness type, in explicit real coordinates. -/
theorem subrepresentationMatrices_definable :
    (Set.univ : Set ℝ).Definable FirstOrder.Language.ring
      {x : RealRepresentationEntry s t d → ℝ |
        Nonempty (SubrepresentationMatrices s t d (decodeRepresentation s t d x) e)} := by
  simpa only [exists_realMatrixWitness_iff] using realMatrixWitness_definable s t d e

end KingDimcaExperiment

#print axioms KingDimcaExperiment.mem_polynomialWitnessLocus_iff
#print axioms KingDimcaExperiment.polynomialWitnessLocus_definable
#print axioms KingDimcaExperiment.subrepresentationMatrices_definable
