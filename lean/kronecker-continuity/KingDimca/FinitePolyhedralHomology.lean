import FiniteGoodCoverHomology
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Contractible

/-! Section 2.1. Positive-coordinate open stars form a finite good cover of
the barycentric carrier of a finite abstract simplicial complex. The finiteness
proof uses `FiniteGoodCoverHomology` and hence DifferentialGeometry's
Mayer–Vietoris theorem. Empty vertex types and missing singletons are allowed. -/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open KroneckerOrdinarySingularEuler

variable {ι : Type} [Fintype ι]

def positiveSupport (x : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => 0 < x i)

@[simp] theorem mem_positiveSupport (x : ι → ℝ) (i : ι) :
    i ∈ positiveSupport x ↔ 0 < x i := by
  classical
  simp [positiveSupport]

def polyhedralCarrier (K : PreAbstractSimplicialComplex ι) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ positiveSupport x ∈ K.faces}

def coordinateStar (K : PreAbstractSimplicialComplex ι) (i : ι) :
    Set (polyhedralCarrier K) := {x | 0 < x.val i}

def starRegion (K : PreAbstractSimplicialComplex ι) (T : Finset ι) : Set (ι → ℝ) :=
  {x | x ∈ polyhedralCarrier K ∧ ∀ i ∈ T, 0 < x i}

def faceBarycenter (T : Finset ι) : ι → ℝ := by
  classical
  exact fun i => if i ∈ T then (T.card : ℝ)⁻¹ else 0

omit [Fintype ι] in
theorem faceBarycenter_nonneg (T : Finset ι) (i : ι) :
    0 ≤ faceBarycenter T i := by
  classical
  simp only [faceBarycenter]
  split_ifs <;> positivity

omit [Fintype ι] in
theorem faceBarycenter_pos (T : Finset ι) (hT : T.Nonempty) {i : ι} (hi : i ∈ T) :
    0 < faceBarycenter T i := by
  classical
  have hc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  simpa [faceBarycenter, hi] using inv_pos.mpr hc

theorem faceBarycenter_sum (T : Finset ι) (hT : T.Nonempty) :
    (∑ i, faceBarycenter T i) = 1 := by
  classical
  have hc : (T.card : ℝ) ≠ 0 := by exact_mod_cast hT.card_pos.ne'
  simp [faceBarycenter, hc]

theorem positiveSupport_nonempty_of_sum_eq_one (x : ι → ℝ)
    (hs : (∑ i, x i) = 1) : (positiveSupport x).Nonempty := by
  classical
  by_contra hn
  have hle : ∀ i, x i ≤ 0 := by
    intro i
    by_contra hi
    exact hn ⟨i, (mem_positiveSupport x i).mpr (lt_of_not_ge hi)⟩
  have hh : (∑ i, x i) ≤ 0 := Finset.sum_nonpos (fun i _ => hle i)
  linarith

theorem starRegion_starConvex (K : PreAbstractSimplicialComplex ι)
    (T : Finset ι) (hT : T.Nonempty) :
    StarConvex ℝ (faceBarycenter T) (starRegion K T) := by
  classical
  intro x hx a b ha hb hab
  rcases hx with ⟨⟨hxnonneg, hxsum, hxface⟩, hxT⟩
  have hTsub : T ⊆ positiveSupport x := fun i hi =>
    (mem_positiveSupport x i).mpr (hxT i hi)
  have hynonneg : ∀ i, 0 ≤ (a • faceBarycenter T + b • x) i := by
    intro i
    exact add_nonneg (mul_nonneg ha (faceBarycenter_nonneg T i))
      (mul_nonneg hb (hxnonneg i))
  have hysum : (∑ i, (a • faceBarycenter T + b • x) i) = 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, faceBarycenter_sum T hT, hxsum, mul_one]
    exact hab
  have hysub : positiveSupport (a • faceBarycenter T + b • x) ⊆
      positiveSupport x := by
    intro i hi
    by_contra hix
    have hxi : x i = 0 := le_antisymm
      (le_of_not_gt (fun h => hix ((mem_positiveSupport x i).mpr h))) (hxnonneg i)
    have hiT : i ∉ T := fun h => hix (hTsub h)
    have hyi := (mem_positiveSupport _ i).mp hi
    simp [faceBarycenter, hiT, hxi] at hyi
  refine ⟨⟨hynonneg, hysum, (K.isRelLowerSet_faces hxface).2 hysub
    (positiveSupport_nonempty_of_sum_eq_one _ hysum)⟩, ?_⟩
  intro i hi
  change 0 < a * faceBarycenter T i + b * x i
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hxT i hi
  · exact add_pos_of_pos_of_nonneg (mul_pos hapos (faceBarycenter_pos T hT hi))
      (mul_nonneg hb (hxnonneg i))

def starIntersectionHomeomorph (K : PreAbstractSimplicialComplex ι) (T : Finset ι) :
    (⋂ i ∈ T, coordinateStar K i) ≃ₜ starRegion K T where
  toFun x := ⟨x.val.val, x.val.property, fun i hi =>
    Set.mem_iInter.mp (Set.mem_iInter.mp x.property i) hi⟩
  invFun x := ⟨⟨x.val, x.property.1⟩,
    Set.mem_iInter.mpr (fun i => Set.mem_iInter.mpr (fun hi => x.property.2 i hi))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

theorem isOpen_coordinateStar (K : PreAbstractSimplicialComplex ι) (i : ι) :
    IsOpen (coordinateStar K i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtypeVal)

theorem coordinateStars_cover (K : PreAbstractSimplicialComplex ι) :
    (⋃ i, coordinateStar K i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := positiveSupport_nonempty_of_sum_eq_one x.val x.property.2.1
  exact ⟨i, (mem_positiveSupport x.val i).mp hi⟩

theorem coordinateStars_good (K : PreAbstractSimplicialComplex ι)
    (T : Finset ι) (hT : T.Nonempty) :
    IsEmpty (⋂ i ∈ T, coordinateStar K i) ∨
      ContractibleSpace (⋂ i ∈ T, coordinateStar K i) := by
  classical
  by_cases hn : (starRegion K T).Nonempty
  · right
    let : ContractibleSpace (starRegion K T) :=
      (starRegion_starConvex K T hT).contractibleSpace hn
    exact (starIntersectionHomeomorph K T).contractibleSpace
  · left
    exact ⟨fun x => hn ⟨(starIntersectionHomeomorph K T x).val,
      (starIntersectionHomeomorph K T x).property⟩⟩

/-- Actual rational singular homology of a finite coordinate polyhedron. -/
theorem polyhedralCarrier_admissible (K : PreAbstractSimplicialComplex ι) :
    Admissible (TopCat.of (polyhedralCarrier K)) :=
  admissible_of_finite_good_open_cover _ (coordinateStar K)
    (isOpen_coordinateStar K) (coordinateStars_cover K) (coordinateStars_good K)

/-- A finite polyhedral homotopy model supplies the exact production realization.
The geometric construction of the model is the only hypothesis beyond its data. -/
def realizationOfFinitePolyhedralHomotopyModel (D : KroneckerPublishedModuli.Datum)
    (K : PreAbstractSimplicialComplex ι)
    (e : ContinuousMap.HomotopyEquiv (KroneckerPublishedModuli.canonical D)
      (polyhedralCarrier K)) : KroneckerScopedRealization.Realization D where
  space := KroneckerPublishedModuli.canonical D
  presentation := KroneckerScopedCanonicalGeometry.canonicalPresentation D
  admissible := admissible_of_homotopyEquiv e (polyhedralCarrier_admissible K)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.coordinateStars_good
#print axioms KingDimcaExperiment.polyhedralCarrier_admissible
#print axioms KingDimcaExperiment.realizationOfFinitePolyhedralHomotopyModel
