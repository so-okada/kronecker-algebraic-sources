import KingWalterPunctureRanks
import KingWalterPunctured

/-! Homology of punctured convex neighbourhoods by cutting along real coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace KingWalterExperiment
open scoped Topology

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def realCuts (f : ι → E →L[ℝ] ℝ) (s : Finset ι) := cuts (fun i => f i) s

theorem side_contractible (f : ι → E →L[ℝ] ℝ) (s : Finset ι) (g : E →L[ℝ] ℝ)
    (B : Set E) (hb : Convex ℝ B) (z : E) (hz : z ∈ B)
    (hg : 0 < g z) (hf : ∀ j ∈ s, f j z = 0) :
    ContractibleSpace (B ∩ (realCuts f s ∪ {x | 0 < g x}) : Set E) := by
  let S := B ∩ (realCuts f s ∪ {x | 0 < g x})
  have h : z ∈ S := ⟨hz, Or.inr hg⟩
  have hs : StarConvex ℝ z S := by
    intro y hy a b ha hb' hab
    by_cases he : b = 0
    · have he' : a = 1 := by linarith
      simpa only [he, he', one_smul, zero_smul, add_zero] using h
    have hpos := lt_of_le_of_ne hb' (Ne.symm he)
    refine ⟨hb hz hy.1 ha hb' hab, ?_⟩
    rcases hy.2 with ⟨j,hj,hne⟩ | hy'
    · left
      refine ⟨j,hj,?_⟩
      change f j (a • z + b • y) ≠ 0
      rw [map_add, map_smul, map_smul, hf j hj, smul_zero, zero_add, smul_eq_mul]
      exact mul_ne_zero he hne
    · right
      change 0 < g (a • z + b • y)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hg.le) (mul_pos hpos hy')
  exact hs.contractibleSpace ⟨z,h⟩

theorem ray_in_open (B : Set E) (ho : IsOpen B) (hz : (0 : E) ∈ B) (v : E) :
    ∃ t : ℝ, 0 < t ∧ t • v ∈ B := by
  have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => t • v) ⁻¹' B := by simpa using hz
  obtain ⟨t,ht,hv⟩ := Metric.isOpen_iff.mp (ho.preimage hc) 0 h0
  refine ⟨t/2, half_pos ht, hv ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos ht)]
  exact half_lt_self ht

theorem realCuts_induction (P : Set E → ℕ → Prop)
    (empty : ∀ W : Set E, IsEmpty W → P W 0)
    (step : ∀ L R : Set E, IsOpen L → IsOpen R → ContractibleSpace L → ContractibleSpace R →
      ∀ k : ℕ, P (L ∩ R) k → P (L ∪ R) (k+1))
    (f : ι → E →L[ℝ] ℝ)
    (axes : ∀ i, ∃ z : E, f i z = 1 ∧ ∀ j, j ≠ i → f j z = 0)
    (s : Finset ι) (B : Set E) (hb : Convex ℝ B) (ho : IsOpen B) (hz : (0 : E) ∈ B) :
    P (B ∩ realCuts f s) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty]
    refine empty _ ⟨fun x => ?_⟩
    obtain ⟨i,hi,_⟩ := x.property.2
    exact Finset.notMem_empty i hi
  | @insert i s hi ih =>
    obtain ⟨z, hzi, hzj⟩ := axes i
    obtain ⟨t, ht, htz⟩ := ray_in_open B ho hz z
    obtain ⟨u, hu, huz⟩ := ray_in_open B ho hz (-z)
    let L := B ∩ (realCuts f s ∪ {x | 0 < f i x})
    let R := B ∩ (realCuts f s ∪ {x | 0 < (-f i) x})
    have hs : IsOpen (realCuts f s) := cuts_open (fun j => (f j).continuous) s
    have hl : IsOpen L := ho.inter (hs.union (isOpen_lt continuous_const (f i).continuous))
    have hr : IsOpen R := ho.inter (hs.union (isOpen_lt continuous_const (-f i).continuous))
    let : ContractibleSpace L := side_contractible f s (f i) B hb _ htz
      (by simpa [hzi] using ht)
      (fun j hj => by rw [map_smul, hzj j (by rintro rfl; contradiction), smul_zero])
    let : ContractibleSpace R := side_contractible f s (-f i) B hb _ huz
      (by simpa [hzi] using hu)
      (fun j hj => by rw [map_smul, map_neg, hzj j (by rintro rfl; contradiction),
        neg_zero, smul_zero])
    have inter : L ∩ R = B ∩ realCuts f s := by
      ext x
      simp only [L, R, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
        neg_apply, neg_pos]
      exact ⟨fun h => ⟨h.1.1, h.1.2.elim id (fun p => h.2.2.resolve_right p.not_gt)⟩,
        fun h => ⟨⟨h.1,Or.inl h.2⟩, ⟨h.1,Or.inl h.2⟩⟩⟩
    have un : B ∩ realCuts f (insert i s) = L ∪ R := by
      ext x
      simp only [L, R, realCuts, cuts, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq,
        Finset.exists_mem_insert, neg_apply, neg_pos, ne_iff_lt_or_gt]
      constructor
      · rintro ⟨hx,(hl' | hr') | he⟩
        · exact Or.inr ⟨hx,Or.inr hl'⟩
        · exact Or.inl ⟨hx,Or.inr hr'⟩
        · exact Or.inl ⟨hx,Or.inl he⟩
      · rintro (⟨hx,he | hp⟩ | ⟨hx,he | hn⟩)
        · exact ⟨hx,Or.inr he⟩
        · exact ⟨hx,Or.inl (Or.inr hp)⟩
        · exact ⟨hx,Or.inr he⟩
        · exact ⟨hx,Or.inl (Or.inl hn)⟩
    rw [un, Finset.card_insert_of_notMem hi]
    apply step L R hl hr inferInstance inferInstance s.card
    rw [inter]
    exact ih

theorem realCuts_ranks (f : ι → E →L[ℝ] ℝ)
    (axes : ∀ i, ∃ z : E, f i z = 1 ∧ ∀ j, j ≠ i → f j z = 0)
    (s : Finset ι) (B : Set E) (hb : Convex ℝ B) (ho : IsOpen B) (hz : (0 : E) ∈ B) :
    PunctureRanks (B ∩ realCuts f s : Set E) s.card := by
  apply realCuts_induction (fun W k => PunctureRanks W k) _ _ f axes s B hb ho hz
  · exact fun _ h => h
  · intro L R hl hr hL hR k h
    exact union_sphere_ranks L R hl hr k h

end KingWalterExperiment
