import KingWalterProductChart

/-! The overlap in a finite product is the complement of a single linear kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace KingWalterExperiment
open Module KroneckerAllMPublishedDatum KroneckerScopedModuli
variable {ι : Type} [Fintype ι] (G : Geometry) {m b : ι → ℕ}

def familyUnion (s : Finset (PivotFamily m b)) : Set (GrassmannFamily G m b) :=
  {x | ∃ I ∈ s, x ∈ familyChart G I}

theorem familyUnion_open (s : Finset (PivotFamily m b)) : IsOpen (familyUnion G s) := by
  rw [show familyUnion G s = ⋃ I ∈ s, familyChart G I by ext; simp [familyUnion]]
  exact isOpen_iUnion fun I => isOpen_iUnion fun _ => familyChart_open G I

def initialFamily (s : Finset (PivotFamily m b)) : Prop :=
  ∀ I ∈ s, ∀ J : PivotFamily m b, familyWeight J < familyWeight I → J ∈ s

variable [DecidableEq ι]

theorem familyCut_iff (s : Finset (PivotFamily m b)) (hs : initialFamily s)
    (I : PivotFamily m b) (hi : I ∈ s)
    (hm : ∀ J ∈ s, familyWeight J ≤ familyWeight I) (z : ∀ i, FreeBlock (I i)) :
    familyCut I z ≠ 0 ↔ (familyHomeo G I z).val ∈ familyUnion G (s.erase I) := by
  let w (i : ι) := freeBlockHomeo (I i) (z i)
  have hx (i : ι) (J : Pivot (m i) (b i)) :
      (familyHomeo G I z).val i ∈ pivotChart G J ↔ hasPivot J (w i).val :=
    mem_pivotChart G J (sliceFull (I i) (w i))
  constructor
  · intro h
    obtain ⟨i,hi'⟩ := Function.ne_iff.mp h
    have he : (w i).val ∈ earlier (I i) := (earlierBlock_ne (I i) (z i)).mp hi'
    obtain ⟨K,hk,hK⟩ := pivot_of_earlier (I i) (w i).property he
    have hl := lighter_update I i K hk
    refine ⟨Function.update I i K,Finset.mem_erase.mpr ⟨ne_of_apply_ne familyWeight hl.ne,
      hs I hi _ hl⟩,?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact (hx i K).mpr hK
    · rw [Function.update_of_ne hj]
      exact (familyHomeo G I z).property j
  · rintro ⟨J,hJ,hxJ⟩ he
    obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hJ
    obtain ⟨i,hi',hle⟩ := lighter_component I J hne (hm J hjs)
    have hc := earlier_of_pivot (I i) (J i) hi' hle (w i).property ((hx i _).mp (hxJ i))
    exact (earlierBlock_ne (I i) (z i)).mpr hc (congrFun he i)

theorem familyOverlap_ranks (s : Finset (PivotFamily m b)) (hs : initialFamily s)
    (I : PivotFamily m b) (hi : I ∈ s) (hm : ∀ J ∈ s, familyWeight J ≤ familyWeight I) :
    PunctureRanks (familyChart G I ∩ familyUnion G (s.erase I) : Set (GrassmannFamily G m b))
      (2 * finrank ℂ (EarlierFamily I)) := by
  let E := ∀ i, FreeBlock (I i)
  let e := (KingDimcaExperiment.univSubtypeHomeomorph E).trans (familyHomeo G I)
  have hc (x : (Set.univ : Set E)) :
      x.val ∈ {z | familyCut I z ≠ 0} ↔ (e x).val ∈ familyUnion G (s.erase I) :=
    familyCut_iff G s hs I hi hm x.val
  have H := normal_fiber_ranks (familyCut I) (familyCut_surjective I)
    Set.univ convex_univ isOpen_univ (Set.mem_univ _)
  rw [finrank_real_of_complex] at H
  exact punctureRanks_homeo (restrictIntersection e hc).symm H

end KingWalterExperiment
