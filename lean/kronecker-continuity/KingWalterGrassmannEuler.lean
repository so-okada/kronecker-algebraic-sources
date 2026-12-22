import KingWalterPivotExchange
import KingWalterPivotCuts
import KingWalterCharts

/-! Count normalized charts in increasing order of the sum of the chosen column indices.
Every overlap with the preceding union is a complex coordinate cut of Euler value zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open Module KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum KroneckerScopedModuli
open scoped Matrix
variable {m b : ℕ}

def pivotUnion (G : Geometry) (s : Finset (Pivot m b)) : Set (G.space (datum m 1 b)) :=
  {x | ∃ I ∈ s, x ∈ pivotChart G I}

theorem pivotUnion_open (G : Geometry) (s : Finset (Pivot m b)) : IsOpen (pivotUnion G s) := by
  rw [show pivotUnion G s = ⋃ I ∈ s, pivotChart G I by ext; simp [pivotUnion]]
  exact isOpen_iUnion fun I => isOpen_iUnion fun _ => pivotChart_open G I

def initialPivots (s : Finset (Pivot m b)) : Prop :=
  ∀ I ∈ s, ∀ J : Pivot m b, pivotWeight J < pivotWeight I → J ∈ s

theorem initial_erase (s : Finset (Pivot m b)) (hs : initialPivots s) (I : Pivot m b)
    (hm : ∀ J ∈ s, pivotWeight J ≤ pivotWeight I) : initialPivots (s.erase I) := by
  intro J hJ K hk
  have hj := (Finset.mem_erase.mp hJ).2
  exact Finset.mem_erase.mpr ⟨fun e => by subst K; exact (not_lt.mpr (hm J hj)) hk,hs J hj K hk⟩

theorem earlier_iff (G : Geometry) (s : Finset (Pivot m b)) (hs : initialPivots s)
    (I : Pivot m b) (hi : I ∈ s) (hm : ∀ J ∈ s, pivotWeight J ≤ pivotWeight I)
    (z : pivotSlice I) : z.val ∈ earlier I ↔ (pivotHomeo G I z).val ∈ pivotUnion G (s.erase I) := by
  change _ ↔ ∃ J ∈ s.erase I, columnProject G m b (sliceFull I z) ∈ pivotChart G J
  simp only [mem_pivotChart,Finset.mem_erase]
  constructor
  · intro h
    obtain ⟨J,hw,hJ⟩ := pivot_of_earlier I z.property h
    exact ⟨J,⟨fun e => by subst J; exact lt_irrefl _ hw,hs I hi J hw⟩,hJ⟩
  · rintro ⟨J,⟨hne,hJ⟩,hp⟩
    exact earlier_of_pivot I J hne (hm J hJ) z.property hp

theorem pivotUnion_euler (G : Geometry) (s : Finset (Pivot m b)) (hs : initialPivots s) :
    HasEuler (pivotUnion G s) s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      rw [show pivotUnion G (∅ : Finset (Pivot m b)) = ∅ by ext; simp [pivotUnion],
        Finset.card_empty, Nat.cast_zero]
      exact empty_euler _
    obtain ⟨I,hi,hm⟩ := Finset.exists_max_image s pivotWeight h
    have hs' := ih (s.erase I) (Finset.erase_ssubset hi) (initial_erase s hs I hm)
    have h0 := transfer_euler (restrictIntersection (pivotHomeo G I)
      (earlier_iff G s hs I hi hm)).symm (pivotOverlap_euler I)
    have h1 := transfer_euler (pivotHomeo G I).symm (pivotSlice_euler I)
    have he : pivotUnion G s = pivotChart G I ∪ pivotUnion G (s.erase I) := by
      conv => lhs; rw [← Finset.insert_erase hi]
      ext x
      simp only [pivotUnion, Set.mem_ofPred_eq, Finset.exists_mem_insert, Set.mem_union]
    have hc : s.card = (s.erase I).card + 1 := by
      rw [← Finset.card_insert_of_notMem (Finset.notMem_erase I s), Finset.insert_erase hi]
    rw [he, hc, Nat.cast_add, Nat.cast_one, add_comm]
    simpa only [sub_zero] using union_euler (pivotChart_open G I)
      (pivotUnion_open G (s.erase I)) h1 hs' h0

theorem grassmann_euler (G : Geometry) (m b : ℕ) :
    HasEuler (G.space (datum m 1 b)) (m.choose b) := by
  have hu : pivotUnion G (Finset.univ : Finset (Pivot m b)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨z,rfl⟩ := (columnProject_quotient G m b).surjective x
    obtain ⟨I,hI⟩ := full_has_pivot z
    exact ⟨I,Finset.mem_univ _,(mem_pivotChart G I z).mpr hI⟩
  have he := pivotUnion_euler G (Finset.univ : Finset (Pivot m b))
    (fun _ _ J _ => Finset.mem_univ J)
  rw [hu,Finset.card_univ,← Nat.card_eq_fintype_card,Set.powersetCard.card,
      Nat.card_eq_fintype_card,Fintype.card_fin] at he
  exact transfer_euler (KingDimcaExperiment.univSubtypeHomeomorph _).symm he

theorem euler_one_b (G : Geometry) (m b : ℕ) : G.euler (datum m 1 b) = m.choose b :=
  by
    obtain ⟨_,he⟩ := grassmann_euler G m b
    exact he

theorem positive_one_b (G : Geometry) (m b : ℕ) (hn : Nonempty (G.space (datum m 1 b))) :
    1 ≤ G.euler (datum m 1 b) := by
  obtain ⟨z,_⟩ := (columnProject_quotient G m b).surjective hn.some
  obtain ⟨I,_⟩ := full_has_pivot z
  have hl : b ≤ m := by simpa using (Set.powersetCard.nonempty_iff.mp ⟨I⟩)
  rw [euler_one_b]
  exact_mod_cast (show 1 ≤ m.choose b from Nat.choose_pos hl)

end KingWalterExperiment
