import GluedStackProduct

/-!
# Refining stacks

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti

variable {X : Type} {k m : ℕ} {U : Set X}

/-- A continuous old section cannot switch between disjoint new graphs
on a connected stratum. -/
theorem fixed_section_index [TopologicalSpace X] (hu : IsConnected U)
    {f : X → ℝ} (cf : ContinuousOn f U) {v : Fin m → X → ℝ}
    (cv : ∀ j, ContinuousOn (v j) U) (hv : ∀ x ∈ U, StrictMono fun j => v j x)
    (hit : ∀ x ∈ U, ∃ j, f x = v j x) :
    ∃ j, EqOn f (v j) U := by
  let A := fun j => {x : U | f x.val = v j x.val}
  have closed (j) : IsClosed (A j) :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp cf)
      (continuousOn_iff_continuous_domRestrict.mp (cv j))
  obtain ⟨x, hx⟩ := hu.nonempty
  obtain ⟨j, hj⟩ := hit x hx
  have eq : (A j)ᶜ = ⋃ l : {l : Fin m // l ≠ j}, A l.val := by
    ext y
    constructor
    · intro hy
      obtain ⟨l, hl⟩ := hit y.val y.property
      have hn : l ≠ j := by rintro rfl; exact hy hl
      exact mem_iUnion.mpr ⟨⟨l, hn⟩, hl⟩
    · intro hy h
      obtain ⟨l, hl⟩ := mem_iUnion.mp hy
      exact l.property ((hv y.val y.property).injective
        ((show f y.val = v l.val y.val from hl).symm.trans h))
  have cl : IsClopen (A j) := by
    refine ⟨closed j, ?_⟩
    rw [← isClosed_compl_iff, eq]
    exact isClosed_iUnion_of_finite fun l => closed l.val
  have conn : IsConnected (univ : Set U) := by
    let := isConnected_iff_connectedSpace.mp hu
    exact isConnected_univ
  refine ⟨j, fun y hy => ?_⟩
  exact cl.connectedComponent_subset (show (⟨x, hx⟩ : U) ∈ A j from hj)
    (conn.subset_connectedComponent (mem_univ _) (mem_univ (⟨y, hy⟩ : U)))

theorem selectedStack_same_cuts {u : Fin k → X → ℝ}
    {x y : X} {s t : ℝ} (I : Set (Fin k)) (J : Set (Fin (k + 1)))
    (left : ∀ i, u i x < s ↔ u i y < t) (right : ∀ i, s < u i x ↔ t < u i y) :
    (x, s) ∈ selectedStack u I J ↔ (y, t) ∈ selectedStack u I J := by
  have eq (i) : u i x = s ↔ u i y = t := by
    rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt,
      left i, right i]
  simp only [selectedStack, mem_ofPred_eq, mem_sectionSet, mem_sectorSet, eq, left, right]

/-- Every selection of old sections and sectors is a selection in a finer
stack, including the newly inserted sections inside selected sectors. -/
theorem refine_stack_selection {u : Fin k → X → ℝ} {v : Fin m → X → ℝ}
    (hv : ∀ x ∈ U, StrictMono fun j => v j x)
    (inc : ∀ i, ∃ j, EqOn (u i) (v j) U) (I : Set (Fin k)) (J : Set (Fin (k + 1))) :
    ∃ I' J', ∀ x ∈ U, ∀ t, (x, t) ∈ selectedStack u I J ↔ (x, t) ∈ selectedStack v I' J' := by
  let S := selectedStack u I J
  let I' := {i | ∃ y ∈ U, ∃ s, (y, s) ∈ sectionSet v i ∧ (y, s) ∈ S}
  let J' := {j | ∃ y ∈ U, ∃ s, (y, s) ∈ sectorSet v j ∧ (y, s) ∈ S}
  refine ⟨I', J', ?_⟩
  intro x hx t
  constructor
  · intro h
    let w := fun i (z : U) => v i z.val
    have mem : ((⟨x, hx⟩, t) : U × ℝ) ∈ (⋃ i, sectionSet w i) ∪ ⋃ j, sectorSet w j := by
      rw [iUnion_sectionSet_union_iUnion_sectorSet (θ := w) (fun z => (hv z.val z.property).monotone)]
      exact mem_univ _
    rcases mem with h' | h'
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h'
      exact Or.inl ⟨i, ⟨x, hx, t, hi, h⟩, hi⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h'
      exact Or.inr ⟨j, ⟨x, hx, t, hj, h⟩, hj⟩
  · rintro (⟨i, ⟨y, hy, s, hys, hs⟩, hxt⟩ | ⟨j, ⟨y, hy, s, hys, hs⟩, hxt⟩)
    · change v i x = t at hxt
      change v i y = s at hys
      refine (selectedStack_same_cuts (u := u) I J (x := y) (s := s) ?_ ?_).mp hs
      · intro l
        obtain ⟨a, ha⟩ := inc l
        rw [ha hy, ha hx, ← hys, ← hxt, (hv y hy).lt_iff_lt, (hv x hx).lt_iff_lt]
      · intro l
        obtain ⟨a, ha⟩ := inc l
        rw [ha hy, ha hx, ← hys, ← hxt, (hv y hy).lt_iff_lt, (hv x hx).lt_iff_lt]
    · obtain ⟨ly, ry⟩ := mem_sectorSet.mp hys
      obtain ⟨lx, rx⟩ := mem_sectorSet.mp hxt
      refine (selectedStack_same_cuts (u := u) I J (x := y) (s := s) ?_ ?_).mp hs
      · intro l
        obtain ⟨a, ha⟩ := inc l
        rw [ha hy, ha hx]
        rcases lt_or_ge a.castSucc j with h | h
        · exact iff_of_true (ly a h) (lx a h)
        · exact iff_of_false (ry a h).not_gt (rx a h).not_gt
      · intro l
        obtain ⟨a, ha⟩ := inc l
        rw [ha hy, ha hx]
        rcases lt_or_ge a.castSucc j with h | h
        · exact iff_of_false (ly a h).not_gt (lx a h).not_gt
        · exact iff_of_true (ry a h) (rx a h)

/-- Adding all the marked heights refines the old selection whenever
each old graph is marked. No index map is required in advance. -/
theorem refine_connected_stack [TopologicalSpace X] (hu : IsConnected U)
    {u : Fin k → X → ℝ} {v : Fin m → X → ℝ}
    (cu : ∀ i, ContinuousOn (u i) U) (cv : ∀ j, ContinuousOn (v j) U)
    (hv : ∀ x ∈ U, StrictMono fun j => v j x)
    (hit : ∀ i x, x ∈ U → ∃ j, u i x = v j x) (I : Set (Fin k)) (J : Set (Fin (k + 1))) :
    ∃ I' J', ∀ x ∈ U, ∀ t, (x, t) ∈ selectedStack u I J ↔ (x, t) ∈ selectedStack v I' J' :=
  refine_stack_selection hv (fun i => fixed_section_index hu (cu i) cv hv (hit i)) I J

end KingDimcaExperiment

#print axioms KingDimcaExperiment.refine_connected_stack

#print axioms KingDimcaExperiment.fixed_section_index
#print axioms KingDimcaExperiment.selectedStack_same_cuts
#print axioms KingDimcaExperiment.refine_stack_selection
