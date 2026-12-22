import RealStableLocusDefinability
import StableOrbitClosed

/-!
The locus of pairs of representations admitting a nonzero intertwiner is
first-order definable over the real field. Both the nonzero condition and all
commutation equations refer to the production vertex matrices.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set KroneckerRingQuiverFamilies KroneckerStableOrbitEuler RealPolynomialComplex
open scoped KingDimcaExperiment

variable {V A : Type} (s t : A → V) (d : V → ℕ)

abbrev RealPairEntry := RealRepresentationEntry s t d ⊕ RealRepresentationEntry s t d
abbrev RealVertexEntry := MatrixEntry d d × Bool
abbrev RealIntertwinerEntry := RealPairEntry s t d ⊕ RealVertexEntry d

def decodeVertexMap (w : RealVertexEntry d → ℝ) : VertexMap d ℂ :=
  fun v i j => decodeComplex w ⟨v, i, j⟩

def encodeVertexMap (f : VertexMap d ℂ) : RealVertexEntry d → ℝ :=
  encodeComplex (fun v => f v.1 v.2.1 v.2.2)

@[simp] theorem decodeVertexMap_encodeVertexMap (f : VertexMap d ℂ) :
    decodeVertexMap d (encodeVertexMap d f) = f := by
  funext v i j
  exact decodeComplex_encodeComplex _ _

def pairLeft (x : RealPairEntry s t d → ℝ) : Family s t d ℂ :=
  decodeRepresentation s t d (x ∘ Sum.inl)

def pairRight (x : RealPairEntry s t d → ℝ) : Family s t d ℂ :=
  decodeRepresentation s t d (x ∘ Sum.inr)

def pairLeftPolynomial (a : A) (i : Fin (d (t a))) (j : Fin (d (s a))) :
    RealPolynomialComplex (RealIntertwinerEntry s t d) :=
  coord (Sum.inl (Sum.inl (⟨a, i, j⟩, false)))
    (Sum.inl (Sum.inl (⟨a, i, j⟩, true)))

def pairRightPolynomial (a : A) (i : Fin (d (t a))) (j : Fin (d (s a))) :
    RealPolynomialComplex (RealIntertwinerEntry s t d) :=
  coord (Sum.inl (Sum.inr (⟨a, i, j⟩, false)))
    (Sum.inl (Sum.inr (⟨a, i, j⟩, true)))

def vertexPolynomial (v : V) (i j : Fin (d v)) :
    RealPolynomialComplex (RealIntertwinerEntry s t d) :=
  coord (Sum.inr (⟨v, i, j⟩, false)) (Sum.inr (⟨v, i, j⟩, true))

def commutationPolynomial (a : A) (i : Fin (d (t a))) (j : Fin (d (s a))) :
    RealPolynomialComplex (RealIntertwinerEntry s t d) :=
  sub (sum (fun k : Fin (d (t a)) =>
    mul (vertexPolynomial s t d (t a) i k) (pairLeftPolynomial s t d a k j)))
    (sum (fun k : Fin (d (s a)) =>
      mul (pairRightPolynomial s t d a i k) (vertexPolynomial s t d (s a) k j)))

@[simp] theorem eval_vertexPolynomial (x : RealPairEntry s t d → ℝ)
    (w : RealVertexEntry d → ℝ) (v : V) (i j : Fin (d v)) :
    (vertexPolynomial s t d v i j).eval (Sum.elim x w) = decodeVertexMap d w v i j := by
  simp [vertexPolynomial, decodeVertexMap, decodeComplex]

@[simp] theorem eval_commutationPolynomial (x : RealPairEntry s t d → ℝ)
    (w : RealVertexEntry d → ℝ) (a : A) (i : Fin (d (t a))) (j : Fin (d (s a))) :
    (commutationPolynomial s t d a i j).eval (Sum.elim x w) =
      commutation s t d (pairLeft s t d x) (pairRight s t d x) (decodeVertexMap d w) a i j := by
  simp [commutationPolynomial, vertexPolynomial, pairLeftPolynomial, pairRightPolynomial,
    decodeVertexMap, pairLeft, pairRight, decodeRepresentation, decodeComplex,
    commutation, Matrix.mul_apply, Matrix.sub_apply, Function.comp_def]

theorem vertexMap_ne_zero_iff (f : VertexMap d ℂ) :
    f ≠ 0 ↔ ∃ v i j, f v i j ≠ 0 := by
  constructor
  · intro hf
    by_contra! hz
    apply hf
    funext v i j
    exact hz v i j
  · rintro ⟨v, i, j, h⟩ hz
    exact h (congrFun (congrFun (congrFun hz v) i) j)

def nonzeroIntertwinerIncidence : Set (RealIntertwinerEntry s t d → ℝ) :=
  {z | (∃ v i j, (vertexPolynomial s t d v i j).eval z ≠ 0) ∧
    (∀ a i j, (commutationPolynomial s t d a i j).eval z = 0)}

theorem mem_nonzeroIntertwinerIncidence_iff (x : RealPairEntry s t d → ℝ)
    (w : RealVertexEntry d → ℝ) :
    Sum.elim x w ∈ nonzeroIntertwinerIncidence s t d ↔
      decodeVertexMap d w ≠ 0 ∧
      commutation s t d (pairLeft s t d x) (pairRight s t d x) (decodeVertexMap d w) = 0 := by
  simp only [nonzeroIntertwinerIncidence, mem_ofPred_eq, eval_vertexPolynomial,
    eval_commutationPolynomial, vertexMap_ne_zero_iff]
  constructor
  · rintro ⟨hn, hc⟩
    exact ⟨hn, funext fun a => funext fun i => funext fun j => hc a i j⟩
  · rintro ⟨hn, hc⟩
    exact ⟨hn, fun a i j => congrFun (congrFun (congrFun hc a) i) j⟩

def realIntertwinerLocus : Set (RealPairEntry s t d → ℝ) :=
  {x | ∃ f : VertexMap d ℂ, f ≠ 0 ∧
    commutation s t d (pairLeft s t d x) (pairRight s t d x) f = 0}

theorem realIntertwinerLocus_eq_projection : realIntertwinerLocus s t d =
    {x | ∃ w, Sum.elim x w ∈ nonzeroIntertwinerIncidence s t d} := by
  ext x
  constructor
  · rintro ⟨f, hn, hc⟩
    refine ⟨encodeVertexMap d f, (mem_nonzeroIntertwinerIncidence_iff s t d x _).mpr ?_⟩
    simpa only [decodeVertexMap_encodeVertexMap] using And.intro hn hc
  · rintro ⟨w, hw⟩
    exact ⟨decodeVertexMap d w, (mem_nonzeroIntertwinerIncidence_iff s t d x w).mp hw⟩

variable [Fintype V] [Fintype A]

theorem nonzeroIntertwinerIncidence_definable :
    (Set.univ : Set ℝ).Definable FirstOrder.Language.ring (nonzeroIntertwinerIncidence s t d) := by
  have heq : nonzeroIntertwinerIncidence s t d =
      (⋃ v, ⋃ i, ⋃ j, {z | (vertexPolynomial s t d v i j).eval z = 0}ᶜ) ∩
      (⋂ a, ⋂ i, ⋂ j, {z | (commutationPolynomial s t d a i j).eval z = 0}) := by
    ext z
    simp [nonzeroIntertwinerIncidence]
  rw [heq]
  exact (Set.definable_iUnion_of_finite fun v => Set.definable_iUnion_of_finite fun i =>
    Set.definable_iUnion_of_finite fun j => (vertexPolynomial s t d v i j).zero_definable.compl).inter
    (Set.definable_iInter_of_finite fun a => Set.definable_iInter_of_finite fun i =>
      Set.definable_iInter_of_finite fun j => (commutationPolynomial s t d a i j).zero_definable)

theorem realIntertwinerLocus_definable :
    (Set.univ : Set ℝ).Definable FirstOrder.Language.ring (realIntertwinerLocus s t d) := by
  rw [realIntertwinerLocus_eq_projection]
  exact (nonzeroIntertwinerIncidence_definable s t d).exists_of_finite

end KingDimcaExperiment

#print axioms KingDimcaExperiment.mem_nonzeroIntertwinerIncidence_iff
#print axioms KingDimcaExperiment.realIntertwinerLocus_definable
