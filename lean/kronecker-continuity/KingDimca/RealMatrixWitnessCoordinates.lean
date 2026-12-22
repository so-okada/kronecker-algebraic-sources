import StabilityMatrixWitness
import RealPolynomialComplex

/-!
Explicit finite real coordinates for the representation matrices and the
inclusion/retraction/arrow matrices witnessing a subrepresentation.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open KroneckerRingQuiverFamilies

abbrev MatrixEntry {V : Type} (r c : V → ℕ) := Σ v : V, Fin (r v) × Fin (c v)
abbrev RepresentationEntry {V A : Type} (s t : A → V) (d : V → ℕ) :=
  Σ a : A, Fin (d (t a)) × Fin (d (s a))
abbrev WitnessEntry {V A : Type} (s t : A → V) (d e : V → ℕ) :=
  MatrixEntry d e ⊕ (MatrixEntry e d ⊕ RepresentationEntry s t e)
abbrev RealRepresentationEntry {V A : Type} (s t : A → V) (d : V → ℕ) :=
  RepresentationEntry s t d × Bool
abbrev RealWitnessEntry {V A : Type} (s t : A → V) (d e : V → ℕ) :=
  WitnessEntry s t d e × Bool
abbrev JointWitnessEntry {V A : Type} (s t : A → V) (d e : V → ℕ) :=
  RealRepresentationEntry s t d ⊕ RealWitnessEntry s t d e

def decodeComplex {σ : Type} (x : σ × Bool → ℝ) (i : σ) : ℂ :=
  ⟨x (i, false), x (i, true)⟩

def encodeComplex {σ : Type} (z : σ → ℂ) (i : σ × Bool) : ℝ :=
  if i.2 then (z i.1).im else (z i.1).re

@[simp] theorem decodeComplex_encodeComplex {σ : Type} (z : σ → ℂ) (i : σ) :
    decodeComplex (encodeComplex z) i = z i := by
  apply Complex.ext <;> simp [decodeComplex, encodeComplex]

@[simp] theorem encodeComplex_decodeComplex {σ : Type} (x : σ × Bool → ℝ) :
    encodeComplex (decodeComplex x) = x := by
  funext i
  rcases i with ⟨i, b⟩
  cases b <;> rfl

variable {V A : Type} (s t : A → V) (d e : V → ℕ)

def decodeRepresentation (x : RealRepresentationEntry s t d → ℝ) : Family s t d ℂ :=
  fun a i j => decodeComplex x ⟨a, i, j⟩

def encodeRepresentation (M : Family s t d ℂ) : RealRepresentationEntry s t d → ℝ :=
  encodeComplex (fun a => M a.1 a.2.1 a.2.2)

@[simp] theorem decodeRepresentation_encodeRepresentation (M : Family s t d ℂ) :
    decodeRepresentation s t d (encodeRepresentation s t d M) = M := by
  funext a i j
  exact decodeComplex_encodeComplex _ _

@[simp] theorem encodeRepresentation_decodeRepresentation
    (x : RealRepresentationEntry s t d → ℝ) :
    encodeRepresentation s t d (decodeRepresentation s t d x) = x :=
  encodeComplex_decodeComplex x

def witnessInclusion (w : RealWitnessEntry s t d e → ℝ) (v : V) :
    Matrix (Fin (d v)) (Fin (e v)) ℂ :=
  fun i j => decodeComplex w (Sum.inl ⟨v, i, j⟩)

def witnessRetraction (w : RealWitnessEntry s t d e → ℝ) (v : V) :
    Matrix (Fin (e v)) (Fin (d v)) ℂ :=
  fun i j => decodeComplex w (Sum.inr (Sum.inl ⟨v, i, j⟩))

def witnessArrow (w : RealWitnessEntry s t d e → ℝ) (a : A) :
    Matrix (Fin (e (t a))) (Fin (e (s a))) ℂ :=
  fun i j => decodeComplex w (Sum.inr (Sum.inr ⟨a, i, j⟩))

def realMatrixWitnessEquations (x : RealRepresentationEntry s t d → ℝ)
    (w : RealWitnessEntry s t d e → ℝ) : Prop :=
  (∀ v, witnessRetraction s t d e w v * witnessInclusion s t d e w v = 1) ∧
  (∀ a, decodeRepresentation s t d x a * witnessInclusion s t d e w (s a) =
    witnessInclusion s t d e w (t a) * witnessArrow s t d e w a)

def encodeWitness {M : Family s t d ℂ} (W : SubrepresentationMatrices s t d M e) :
    RealWitnessEntry s t d e → ℝ :=
  encodeComplex (Sum.elim (fun b => W.inclusion b.1 b.2.1 b.2.2)
    (Sum.elim (fun c => W.retraction c.1 c.2.1 c.2.2)
      (fun a => W.arrow a.1 a.2.1 a.2.2)))

@[simp] theorem witnessInclusion_encodeWitness {M : Family s t d ℂ}
    (W : SubrepresentationMatrices s t d M e) :
    witnessInclusion s t d e (encodeWitness s t d e W) = W.inclusion := by
  funext v i j
  exact decodeComplex_encodeComplex _ _

@[simp] theorem witnessRetraction_encodeWitness {M : Family s t d ℂ}
    (W : SubrepresentationMatrices s t d M e) :
    witnessRetraction s t d e (encodeWitness s t d e W) = W.retraction := by
  funext v i j
  exact decodeComplex_encodeComplex _ _

@[simp] theorem witnessArrow_encodeWitness {M : Family s t d ℂ}
    (W : SubrepresentationMatrices s t d M e) :
    witnessArrow s t d e (encodeWitness s t d e W) = W.arrow := by
  funext a i j
  exact decodeComplex_encodeComplex _ _

/-- Real-coordinate solutions are exactly the original matrix witnesses. -/
theorem exists_realMatrixWitness_iff (x : RealRepresentationEntry s t d → ℝ) :
    (∃ w, realMatrixWitnessEquations s t d e x w) ↔
      Nonempty (SubrepresentationMatrices s t d (decodeRepresentation s t d x) e) := by
  constructor
  · rintro ⟨w, hl, hi⟩
    exact ⟨{
      inclusion := witnessInclusion s t d e w
      retraction := witnessRetraction s t d e w
      arrow := witnessArrow s t d e w
      left_inverse := hl
      invariant := hi
    }⟩
  · rintro ⟨W⟩
    refine ⟨encodeWitness s t d e W, ?_⟩
    simp only [realMatrixWitnessEquations, witnessRetraction_encodeWitness,
      witnessInclusion_encodeWitness, witnessArrow_encodeWitness]
    exact ⟨W.left_inverse, W.invariant⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.exists_realMatrixWitness_iff
