import KroneckerBLMMRFlagAdaptedCover
import KroneckerBLMMRFlagCoverPair
import KroneckerBLMMRFlagBundleCharts
import KroneckerBLMMRFlagEmptyFactors
import KroneckerBLMMRFlagRankTest
import KroneckerBLMMRFlagSections
import KroneckerBLMMRFlagFineCovers

/-!
# A wall calculation with finite covers of pairs

Additivity is proved separately on each side. If a difference is
empty, its Euler number vanishes and the common locus equals that
entire side. This also handles two zero ranks without any cover of the
common open locus.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace BLMMRPrimitive.Flags
open KroneckerScopedModuli KingWalterExperiment

variable {m : ℕ} {L S T : Finset Label} {w : Label → ℚ} {c : ℚ}

def PairWalls (m : ℕ) (L : Finset Label) (w : Label → ℚ) : Prop :=
  ∀ c S T, Tied L w c S T → rate T < rate S →
    (locus m w c S).Nonempty → (locus m w c T).Nonempty →
    let X := side m w c (S ∪ T) S
    let Y := side m w c (S ∪ T) T
    FineCovers (orbit (locus m w c S)) ∧ FineCovers (orbit (locus m w c T)) ∧
      (PositiveRank m S T → PairCover X (X ∩ Y)) ∧
      (PositiveRank m T S → PairCover Y (X ∩ Y))

/-- Intersections disjoint from the closed locus may use any contractible
model. This includes a zero-dimensional chart missing the locus. -/
def AdaptedWalls (m : ℕ) (L : Finset Label) (w : Label → ℚ) : Prop :=
  ∀ c S T, Tied L w c S T → rate T < rate S →
    (locus m w c S).Nonempty → (locus m w c T).Nonempty →
    let X := side m w c (S ∪ T) S
    let Y := side m w c (S ∪ T) T
    FineCovers (orbit (locus m w c S)) ∧ FineCovers (orbit (locus m w c T)) ∧
      (PositiveRank m S T → AdaptedCover (orbit X) (orbit (X \ (X ∩ Y))) (orbit (X ∩ Y))) ∧
      (PositiveRank m T S → AdaptedCover (orbit Y) (orbit (Y \ (X ∩ Y))) (orbit (X ∩ Y)))

theorem PairWalls.adapted (h : PairWalls m L w) : AdaptedWalls m L w := by
  intro c S T ht hr hs hu
  obtain ⟨ha,hb,hx,hy⟩ := h c S T ht hr hs hu
  exact ⟨ha,hb,fun hp => (hx hp).adapted,fun hp => (hy hp).adapted⟩

private theorem adapted_add {R : Finset Label} {X D : Set (Blocks m R R)}
    (hd : D ⊆ X) (h : (X \ D).Nonempty → AdaptedCover (orbit X) (orbit (X \ D)) (orbit D)) :
    orbitEuler X = orbitEuler D + orbitEuler (X \ D) := by
  by_cases hn : (X \ D).Nonempty
  · obtain ⟨i,j,hx,ha,hv⟩ := (h hn).euler
    rw [orbitEuler_of_hasEuler hx,orbitEuler_of_hasEuler ha,orbitEuler_of_hasEuler hv,add_comm]
  · have he := Set.not_nonempty_iff_eq_empty.mp hn
    have hx : X = D := Set.Subset.antisymm (Set.sdiff_eq_empty.mp he) hd
    rw [he,orbitEuler_empty,add_zero,hx]

private theorem atlas_of_fine {X : Type} [TopologicalSpace X] (h : FineCovers X) :
    Nonempty (GoodAtlas X) := by
  obtain ⟨A,_⟩ := h (fun _ => Set.univ) (fun _ => isOpen_univ) (fun _ => Set.mem_univ _)
  exact ⟨A⟩

theorem AdaptedWalls.step (G : Geometry) (hw : Decreasing L w) (hg : Generic L w)
    (h : AdaptedWalls m L w) (ht : Tied L w c S T) (hr : rate T < rate S) :
    LocalLoci m S T (orbitEuler (side m w c (S ∪ T) T)) (orbitEuler (side m w c (S ∪ T) S))
      (orbitEuler (locus m w c S)) (orbitEuler (locus m w c T)) := by
  let X := side m w c (S ∪ T) S
  let Y := side m w c (S ∪ T) T
  have h₁ : X \ Y = nonsplit m w c (S ∪ T) T := changed_eq_nonsplit m hw hg ht
  have h₂ : Y \ X = nonsplit m w c (S ∪ T) S := opposite_eq_nonsplit m hw hg ht
  by_cases hn : (locus m w c S).Nonempty ∧ (locus m w c T).Nonempty
  · obtain ⟨ha,hb,hp,hq⟩ := h c S T ht hr hn.1 hn.2
    obtain ⟨u⟩ := atlas_of_fine ha
    obtain ⟨v⟩ := atlas_of_fine hb
    obtain ⟨x,hx⟩ := u.finite_euler
    obtain ⟨y,hy⟩ := v.finite_euler
    have hf : FactorCharts (locus m w c S) (locus m w c T) :=
      ⟨local_lifts_locus m hw ht.1 c,local_lifts_locus m hw ht.2.1 c,⟨u⟩,ha.pair hb,hb.pair ha⟩
    obtain ⟨A,hA,C,hC,_,bp,bn,_⟩ := hf.bundles hw hg ht hn.1 hn.2 True.intro
    have hb' := u.prod_euler hx hy
    have ep := orbitEuler_of_hasEuler (bp.euler hb' (lines_euler G _))
    have en := orbitEuler_of_hasEuler (bn.euler hb' (lines_euler G _))
    have hX : X \ (X ∩ Y) = nonsplit m w c (S ∪ T) T := by
      refine Eq.trans ?_ h₁
      ext z
      simp only [Set.mem_sdiff,Set.mem_inter_iff]
      tauto
    have hY : Y \ (X ∩ Y) = nonsplit m w c (S ∪ T) S := by
      refine Eq.trans ?_ h₂
      ext z
      simp only [Set.mem_sdiff,Set.mem_inter_iff]
      tauto
    have ex := adapted_add (Set.inter_subset_left : X ∩ Y ⊆ X) (by
      intro hne
      rw [hX] at hne
      exact hp ((nonsplit_rank_test hw hg ht rfl).mp hne).2.2)
    have ey := adapted_add (Set.inter_subset_right : X ∩ Y ⊆ Y) (by
      intro hne
      rw [hY] at hne
      exact hq ((nonsplit_rank_test hw hg ht.flip (Finset.union_comm T S)).mp hne).2.2)
    rw [hX,ep] at ex
    rw [hY,en] at ey
    obtain ⟨θ,hθ⟩ := common_parameter (m := m) hw c (slope w c S)
    refine Or.inr ⟨θ,A,C,orbitEuler (X ∩ Y),(hθ S ht.1 rfl A).mpr hA,
      (hθ T ht.2.1 ht.2.2.2.symm C).mpr hC,?_,?_⟩
    · rw [orbitEuler_of_hasEuler hx,orbitEuler_of_hasEuler hy,mul_assoc]
      exact ex
    · rw [orbitEuler_of_hasEuler hx,orbitEuler_of_hasEuler hy,mul_assoc]
      exact ey
  · obtain ⟨hp,hq⟩ := empty_nonsplit_of_factor ht hn
    have he : X = Y := Set.Subset.antisymm (Set.sdiff_eq_empty.mp (h₁.trans hp))
      (Set.sdiff_eq_empty.mp (h₂.trans hq))
    refine Or.inl ⟨?_,congrArg orbitEuler he⟩
    by_cases hs : (locus m w c S).Nonempty
    · rw [Set.not_nonempty_iff_eq_empty.mp (fun hT => hn ⟨hs,hT⟩),orbitEuler_empty,mul_zero]
    · rw [Set.not_nonempty_iff_eq_empty.mp hs,orbitEuler_empty,zero_mul]

theorem AdaptedWalls.law (G : Geometry) (hw : Decreasing L w) (hg : Generic L w)
    (h : AdaptedWalls m L w) : ChamberLaw m L w (values m L w) := by
  apply wall_law_of_regular hg
  intro x c y S T _ _ _ _ _ _ ht hr
  exact h.step G hw hg ht hr

theorem PairWalls.step (G : Geometry) (hw : Decreasing L w) (hg : Generic L w)
    (h : PairWalls m L w) (ht : Tied L w c S T) (hr : rate T < rate S) :
    LocalLoci m S T (orbitEuler (side m w c (S ∪ T) T)) (orbitEuler (side m w c (S ∪ T) S))
      (orbitEuler (locus m w c S)) (orbitEuler (locus m w c T)) :=
  h.adapted.step G hw hg ht hr

theorem PairWalls.law (G : Geometry) (hw : Decreasing L w) (hg : Generic L w)
    (h : PairWalls m L w) : ChamberLaw m L w (values m L w) :=
  h.adapted.law G hw hg

end BLMMRPrimitive.Flags
end
