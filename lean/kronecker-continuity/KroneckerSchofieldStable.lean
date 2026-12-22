import KroneckerSchofieldIncidence
import KroneckerSchofieldNull

/-! Generic stable tuples for all positive dimensions of negative Tits form. -/

noncomputable section
set_option autoImplicit false
namespace KroneckerSchofield
open Module MeasureTheory Set KroneckerFiniteQuiverHom
open KroneckerReflectionPairModel KroneckerCanonicalKroneckerModuli

abbrev MatrixTuple (m a b : ℕ) := Fin m → Space a →L[ℂ] Space b

variable {m a b : ℕ}

def asPair (R : MatrixTuple m a b) : PairRep m a b :=
  fun i => (R i).toLinearMap

/-- Dimension pairs forbidden by strict stability at weight (b,-a). -/
def forbidden (a b u v : ℕ) : Prop :=
  0 < u+v ∧ u+v < a+b ∧ 0 ≤ (b : ℤ)*u - (a : ℤ)*v

/-- The chart contributes only for a forbidden dimension pair. -/
def badChart (m : ℕ) (A : Submodule ℂ (Space a)) (B : Submodule ℂ (Space b)) :
    Set (MatrixTuple m a b) :=
  {R | forbidden a b (finrank ℂ (basePlane A)) (finrank ℂ (basePlane B)) ∧
    R ∈ range (incidence m A B)}

theorem chart_dimension_lt (ha : 0 < a) (hb : 0 < b)
    (hq : (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b < 0)
    (A : Submodule ℂ (Space a)) (B : Submodule ℂ (Space b))
    (h : forbidden a b (finrank ℂ (basePlane A)) (finrank ℂ (basePlane B))) :
    finrank ℂ (Parameters m A B) < finrank ℂ (MatrixTuple m a b) := by
  have hE : finrank ℂ (Space a) = a := by simp [Space]
  have hF : finrank ℂ (Space b) = b := by simp [Space]
  unfold MatrixTuple
  rw [parameters_rank, arrows_rank, hE, hF]
  exact parameter_count_lt m a b _ _ _ _ ha hb hq
    ((basePlane_rank A).trans hE) ((basePlane_rank B).trans hF) h.1 h.2.1 h.2.2

theorem unstable_subset (m a b : ℕ) :
    {R : MatrixTuple m a b | ¬ PairStable (asPair R)} ⊆
      ⋃ I : Set (Fin a), ⋃ J : Set (Fin b), badChart m (axes I) (axes J) := by
  intro R hR
  by_contra hout
  apply hR
  intro U W hinv hn hp
  by_contra! hw
  obtain ⟨I, hI⟩ := exists_axes_complement U
  obtain ⟨J, hJ⟩ := exists_axes_complement W
  apply hout
  refine mem_iUnion.mpr ⟨I, mem_iUnion.mpr ⟨J, ?_, mem_incidence_range hI hJ R hinv⟩⟩
  rw [chart_rank hI, chart_rank hJ]
  exact ⟨hn, hp, hw⟩

/-- Every tuple in the forbidden chart has an actual destabilizing pair. -/
theorem badChart_unstable (A : Submodule ℂ (Space a)) (B : Submodule ℂ (Space b)) :
    badChart m A B ⊆ {R : MatrixTuple m a b | ¬ PairStable (asPair R)} := by
  rintro _ ⟨hd, p, rfl⟩ hstable
  let U := LinearMap.range (graphLift p.1.1).toLinearMap
  let W := LinearMap.range (graphLift p.1.2).toLinearMap
  have hinv : PairInvariant (asPair (incidence m A B p)) U W := by
    rintro i _ ⟨x, rfl⟩
    exact ⟨(p.2 i).1 x, (incidence_graph p i x).symm⟩
  rw [chart_rank (graph_compl p.1.1), chart_rank (graph_compl p.1.2)] at hd
  exact (not_lt_of_ge hd.2.2) (hstable U W hinv hd.1 hd.2.1)

theorem unstable_eq_union (m a b : ℕ) :
    {R : MatrixTuple m a b | ¬ PairStable (asPair R)} =
      ⋃ I : Set (Fin a), ⋃ J : Set (Fin b), badChart m (axes I) (axes J) := by
  apply Set.Subset.antisymm (unstable_subset m a b)
  exact iUnion_subset fun I => iUnion_subset fun J => badChart_unstable (axes I) (axes J)

section Measure
variable [MeasurableSpace (MatrixTuple m a b)] [BorelSpace (MatrixTuple m a b)]
  (μ : Measure (MatrixTuple m a b)) [μ.IsAddHaarMeasure]

set_option maxHeartbeats 1000000 in
theorem badChart_null (ha : 0 < a) (hb : 0 < b)
    (hq : (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b < 0)
    (A : Submodule ℂ (Space a)) (B : Submodule ℂ (Space b)) :
    μ (badChart m A B) = 0 := by
  by_cases h : forbidden a b (finrank ℂ (basePlane A)) (finrank ℂ (basePlane B))
  · have hd := chart_dimension_lt ha hb hq A B h
    have hz := null_range (E := Parameters m A B) (F := MatrixTuple m a b)
      (f := incidence m A B) μ (differentiable_incidence m A B) hd
    exact measure_mono_null (fun _ hx => hx.2) hz
  · simp [badChart, h]

/-- Almost every tuple is stable, including when a and b have a common factor. -/
theorem unstable_null (ha : 0 < a) (hb : 0 < b)
    (hq : (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b < 0) :
    μ {R : MatrixTuple m a b | ¬ PairStable (asPair R)} = 0 := by
  classical
  rw [unstable_eq_union m a b]
  apply measure_iUnion_null
  intro I
  apply measure_iUnion_null
  intro J
  exact badChart_null μ ha hb hq (axes I) (axes J)

end Measure

theorem exists_stable_tuple (ha : 0 < a) (hb : 0 < b)
    (hq : (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b < 0) :
    ∃ R : MatrixTuple m a b, PairStable (asPair R) := by
  borelize (MatrixTuple m a b)
  let μ : Measure (MatrixTuple m a b) := Measure.addHaar
  have hz := unstable_null μ ha hb hq
  by_contra! h
  have hall : {R : MatrixTuple m a b | ¬ PairStable (asPair R)} = univ :=
    Set.eq_univ_of_forall h
  rw [hall] at hz
  exact (IsOpen.measure_pos μ isOpen_univ Set.univ_nonempty).ne' hz

/-- Stable representations in the imaginary-root region, including noncoprime dimensions. -/
theorem schofield_imaginary_stable (m a b : ℕ) :
    3 ≤ m → 0 < a → 0 < b →
    (a : ℤ)^2 + (b : ℤ)^2 - (m : ℤ)*a*b ≤ 0 →
    ∃ R : Representation (source m) (target m) (dimension a b),
      Stable (character a b) R := by
  intro hm ha hb hq
  obtain ⟨R, hR⟩ := exists_stable_tuple ha hb (strict_tits m a b hm ha hq)
  exact ⟨toRepresentation (asPair R), (KroneckerReflectionPairStability.stable_iff _).mpr hR⟩

end KroneckerSchofield
