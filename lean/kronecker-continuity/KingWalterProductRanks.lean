import KingWalterProductOverlap

/-! Evenness for a finite product by the simultaneous pivot filtration. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace KingWalterExperiment
open Module KroneckerAllMPublishedDatum KroneckerScopedModuli
variable {ι : Type} [Fintype ι] (G : Geometry) {m b : ι → ℕ}

open KingDimcaExperiment KroneckerOrdinarySingularEuler
def familyCount (s : Finset (PivotFamily m b)) (n : ℕ) : ℕ :=
  ∑ I ∈ s, if n = 2*finrank ℂ (EarlierFamily I) then 1 else 0

theorem familyUnion_ranks [DecidableEq ι] (s : Finset (PivotFamily m b)) (hs : initialFamily s) :
    EvenRanks (familyUnion G s) (familyCount s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      rw [show familyUnion G (∅ : Finset (PivotFamily m b)) = ∅ by ext; simp [familyUnion]]
      refine ⟨empty_admissible _,fun n => ?_,fun n _ => ?_⟩
      · rw [betti_empty]
        simp [familyCount]
      · simp [familyCount]
    obtain ⟨I,hi,hm⟩ := Finset.exists_max_image s familyWeight h
    have hs' := ih (s.erase I) (Finset.erase_ssubset hi) (by
      intro J hJ K hk
      have hj := (Finset.mem_erase.mp hJ).2
      exact Finset.mem_erase.mpr ⟨fun e => by subst K; exact (not_lt.mpr (hm J hj)) hk,hs J hj K hk⟩)
    have h0 := familyOverlap_ranks G s hs I hi hm
    let : ContractibleSpace (familyChart G I) :=
      (familyHomeo G I).contractibleSpace_iff.mp inferInstance
    have he : familyUnion G s = familyChart G I ∪ familyUnion G (s.erase I) := by
      conv => lhs; rw [← Finset.insert_erase hi]
      ext x
      simp only [familyUnion, Set.mem_ofPred_eq, Finset.exists_mem_insert, Set.mem_union]
    have hr : familyCount s = fun n =>
        (if n = 2*finrank ℂ (EarlierFamily I) then 1 else 0) + familyCount (s.erase I) n := by
      funext n
      unfold familyCount
      exact (Finset.add_sum_erase s _ hi).symm
    rw [he,hr]
    exact evenRanks_union _ _ (familyChart_open G I) (familyUnion_open G (s.erase I))
      _ hs' _ h0


theorem product_grassmann_ranks (m b : ι → ℕ) [DecidableEq ι] :
    EvenRanks (GrassmannFamily G m b) (familyCount (Finset.univ : Finset (PivotFamily m b))) := by
  have hu : familyUnion G (Finset.univ : Finset (PivotFamily m b)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨I,hI⟩ := familyChart_cover G x
    exact ⟨I,Finset.mem_univ _,hI⟩
  have he := familyUnion_ranks G (Finset.univ : Finset (PivotFamily m b))
    (fun _ _ J _ => Finset.mem_univ J)
  rw [hu] at he
  exact evenRanks_homeo (univSubtypeHomeomorph _).symm he

theorem product_grassmann_odd (m b : ι → ℕ) (n : ℕ) (hn : Odd n) :
    betti (TopCat.of (GrassmannFamily G m b)) n = 0 := by
  classical
  have h := product_grassmann_ranks G m b
  exact (h.2.1 n).trans (h.2.2 n hn)

end KingWalterExperiment
