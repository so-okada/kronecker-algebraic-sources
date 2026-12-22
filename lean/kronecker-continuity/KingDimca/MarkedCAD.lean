import StackRefinement
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import Mathlib.Data.Finset.Sort

/-! Section 2.1. Refine a cylindrical decomposition to respect finite marks.
The existence theorem is from TauCeti.Geometry.RealAlgebraic.CAD.Existence. -/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti

variable {n : ℕ}

/-- Filter an adapted stack down to precisely the marked sections.
A finite fiber cannot contain even one open sector. -/
theorem finite_marks_cad {M : Set (Fin (n + 1) → ℝ)} (hs : IsSemialgebraic M)
    (fin : ∀ x : Fin n → ℝ, {t : ℝ | Fin.cons t x ∈ M}.Finite) :
    ∃ D, IsCAD n D ∧ ∀ C ∈ D, ∃ k : ℕ, ∃ v : Fin k → C → ℝ,
      (∀ i, Continuous (v i)) ∧ (∀ x, StrictMono fun i => v i x) ∧
      ∀ (x : C) (t : ℝ), Fin.cons t x.val ∈ M ↔ ∃ i, v i x = t := by
  classical
  obtain ⟨D, hd, hsub⟩ := hs.exists_isCAD_subset_or_disjoint
  cases hd with
  | succ k θ hb hθ =>
    refine ⟨_, hb, ?_⟩
    intro C hc
    let v := θ C
    have st := hθ C hc
    have adapted (A) (hA : A ∈ stackCells C v) : A ⊆ M ∨ Disjoint A M :=
      hsub A (mem_iUnion₂.mpr ⟨C, hc, hA⟩)
    let I := Finset.univ.filter fun i => cylinder C '' sectionSet v i ⊆ M
    let e := I.orderIsoOfFin (show I.card = I.card from rfl)
    refine ⟨I.card, fun i => v (e i).val, fun i => st.continuous _, ?_, ?_⟩
    · intro x i j hij
      exact st.strictMono x (show (e i).val < (e j).val from e.strictMono hij)
    intro x t
    constructor
    · intro hm
      have part : (x, t) ∈ (⋃ i, sectionSet v i) ∪ ⋃ j, sectorSet v j := by
        rw [iUnion_sectionSet_union_iUnion_sectorSet (θ := v) (fun z => (st.strictMono z).monotone)]
        exact mem_univ _
      rcases part with h | h
      · obtain ⟨i, hi⟩ := mem_iUnion.mp h
        have sub := (adapted _ (image_cylinder_sectionSet_mem_stackCells i)).resolve_right
          fun d => disjoint_left.mp d (mem_image_of_mem _ hi) hm
        have mi : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub⟩
        obtain ⟨j, hj⟩ := e.surjective ⟨i, mi⟩
        refine ⟨j, ?_⟩
        change v (e j).val x = t
        rw [hj]
        exact hi
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h
        have sub := (adapted _ (image_cylinder_sectorSet_mem_stackCells j)).resolve_right
          fun d => disjoint_left.mp d (mem_image_of_mem _ hj) hm
        let V := (fun s : ℝ => (x, s)) ⁻¹' sectorSet v j
        have ho : IsOpen V :=
          (isOpen_sectorSet st.continuous j).preimage (continuous_const.prodMk continuous_id)
        obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp ho t hj
        exfalso
        apply Set.Ioo_infinite (show t < t + r by linarith)
        apply (fin x.val).subset
        intro w hw
        have hball : w ∈ Metric.ball t r := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          obtain ⟨l, h⟩ := hw
          constructor <;> linarith
        exact sub ⟨(x, w), hb hball, rfl⟩
    · rintro ⟨i, rfl⟩
      exact (Finset.mem_filter.mp (e i).property).2 ⟨(x, v (e i).val x), rfl, rfl⟩

/-- One base CAD works for every selection whose defining graphs
are continuous on the base cell and included in the marks. -/
theorem marked_cad_refinement {M : Set (Fin (n + 1) → ℝ)} (hs : IsSemialgebraic M)
    (fin : ∀ x : Fin n → ℝ, {t : ℝ | Fin.cons t x ∈ M}.Finite) :
    ∃ D, IsCAD n D ∧ ∀ C ∈ D, ∃ k : ℕ, ∃ v : Fin k → C → ℝ,
      (∀ i, Continuous (v i)) ∧ (∀ x, StrictMono fun i => v i x) ∧
      (∀ (x : C) (t : ℝ), Fin.cons t x.val ∈ M ↔ ∃ i, v i x = t) ∧
      ∀ (m : ℕ) (u : Fin m → C → ℝ), (∀ i, Continuous (u i)) →
        (∀ i x, Fin.cons (u i x) x.val ∈ M) →
        ∀ I J, ∃ I' J', selectedStack u I J = selectedStack v I' J' := by
  obtain ⟨D, hd, h⟩ := finite_marks_cad hs fin
  refine ⟨D, hd, fun C hc => ?_⟩
  obtain ⟨k, v, cv, hv, marks⟩ := h C hc
  refine ⟨k, v, cv, hv, marks, ?_⟩
  intro m u cu hit I J
  let := isConnected_iff_connectedSpace.mp (hd.isConnected hc)
  have inc (i) (x : C) (_ : x ∈ (univ : Set C)) : ∃ j, u i x = v j x := by
    obtain ⟨j, hj⟩ := (marks x _).mp (hit i x)
    exact ⟨j, hj.symm⟩
  obtain ⟨I', J', eq⟩ := refine_connected_stack isConnected_univ
    (fun i => (cu i).continuousOn) (fun i => (cv i).continuousOn) (fun x _ => hv x) inc I J
  exact ⟨I', J', Set.ext fun z => eq z.1 (mem_univ _) z.2⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.finite_marks_cad
#print axioms KingDimcaExperiment.marked_cad_refinement
