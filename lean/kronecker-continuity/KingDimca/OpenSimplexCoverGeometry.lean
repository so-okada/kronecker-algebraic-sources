import FinitePolyhedralHomology
import Mathlib.Data.Finset.Max

/-!
Geometry of a finite union of relatively open coordinate simplices. The chosen
faces need not be closed under taking subfaces. Strict separation of coordinate
blocks gives open sets whose nonempty intersections have nested face indices.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

variable {ι : Type} [Fintype ι]

/-- The union of exactly the relatively open coordinate faces selected by F. -/
def openFaceUnion (F : Set (Finset ι)) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ positiveSupport x ∈ F}

/-- Coordinates on T are positive and strictly larger than those outside T. -/
def orderRegion (T : Finset ι) : Set (ι → ℝ) :=
  {x | (∀ i ∈ T, 0 < x i) ∧ ∀ i ∈ T, ∀ j ∉ T, x j < x i}

omit [Fintype ι] in
theorem orderRegions_nested (S T : Finset ι) (x : ι → ℝ)
    (hS : x ∈ orderRegion S) (hT : x ∈ orderRegion T) : S ⊆ T ∨ T ⊆ S := by
  classical
  by_cases h : S ⊆ T
  · exact Or.inl h
  · right
    obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp h
    intro j hjT
    by_contra hjS
    exact (lt_asymm (hS.2 i hiS j hjS) (hT.2 j hjT i hiT))

omit [Fintype ι] in
theorem orderRegion_convex (T : Finset ι) : Convex ℝ (orderRegion T) := by
  intro x hx y hy a b ha hb hab
  have hp : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < a * u + b * v := by
    intro u v hu hv
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb' : b = 1 := by linarith
      simpa [hb'] using hv
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu) (mul_nonneg hb hv.le)
  constructor
  · intro i hi
    exact hp (hx.1 i hi) (hy.1 i hi)
  · intro i hi j hj
    have h := hp (sub_pos.mpr (hx.2 i hi j hj)) (sub_pos.mpr (hy.2 i hi j hj))
    change a * x j + b * y j < a * x i + b * y i
    nlinarith

theorem isOpen_orderRegion (T : Finset ι) : IsOpen (orderRegion T) := by
  have heq : orderRegion T =
      (⋂ i ∈ T, {x : ι → ℝ | 0 < x i}) ∩
      (⋂ i ∈ T, ⋂ j ∈ (T : Set ι)ᶜ, {x : ι → ℝ | x j < x i}) := by
    ext x
    simp [orderRegion]
  rw [heq]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
        isOpen_lt (continuous_apply j) (continuous_apply i))

def restrictedNormalize (T : Finset ι) (x : ι → ℝ) : ι → ℝ := by
  classical
  exact fun i => if i ∈ T then x i / (∑ j ∈ T, x j) else 0

omit [Fintype ι] in
theorem restrictedNormalize_den_pos (T : Finset ι) (x : ι → ℝ)
    (hT : T.Nonempty) (hx : ∀ i ∈ T, 0 < x i) : 0 < ∑ i ∈ T, x i :=
  Finset.sum_pos (fun i hi => hx i hi) hT

omit [Fintype ι] in
theorem restrictedNormalize_nonneg (T : Finset ι) (x : ι → ℝ)
    (hT : T.Nonempty) (hx : ∀ i ∈ T, 0 < x i) (i : ι) :
    0 ≤ restrictedNormalize T x i := by
  classical
  by_cases hi : i ∈ T
  · simpa [restrictedNormalize, hi] using
      (div_pos (hx i hi) (restrictedNormalize_den_pos T x hT hx)).le
  · simp [restrictedNormalize, hi]

theorem restrictedNormalize_sum (T : Finset ι) (x : ι → ℝ)
    (hT : T.Nonempty) (hx : ∀ i ∈ T, 0 < x i) :
    (∑ i, restrictedNormalize T x i) = 1 := by
  classical
  have hd := restrictedNormalize_den_pos T x hT hx
  simp [restrictedNormalize, ← Finset.sum_div, ne_of_gt hd]

theorem positiveSupport_restrictedNormalize (T : Finset ι) (x : ι → ℝ)
    (hT : T.Nonempty) (hx : ∀ i ∈ T, 0 < x i) :
    positiveSupport (restrictedNormalize T x) = T := by
  classical
  ext i
  rw [mem_positiveSupport]
  by_cases hi : i ∈ T
  · simp only [hi, iff_true, restrictedNormalize, ite_eq_left]
    exact div_pos (hx i hi) (restrictedNormalize_den_pos T x hT hx)
  · simp [restrictedNormalize, hi]

omit [Fintype ι] in
theorem restrictedNormalize_mem_orderRegion (S T : Finset ι) (x : ι → ℝ)
    (hST : S ⊆ T) (hT : T.Nonempty) (hxT : ∀ i ∈ T, 0 < x i)
    (hxS : x ∈ orderRegion S) : restrictedNormalize T x ∈ orderRegion S := by
  classical
  have hd := restrictedNormalize_den_pos T x hT hxT
  constructor
  · intro i hi
    simpa [restrictedNormalize, hST hi] using div_pos (hxS.1 i hi) hd
  · intro i hi j hj
    by_cases hjT : j ∈ T
    · simpa [restrictedNormalize, hST hi, hjT] using
        (div_lt_div_of_pos_right (hxS.2 i hi j hj) hd)
    · simpa [restrictedNormalize, hST hi, hjT] using div_pos (hxS.1 i hi) hd

theorem openFaceUnion_segment_mem (F : Set (Finset ι)) (c x : ι → ℝ)
    (hc : c ∈ openFaceUnion F) (hx : x ∈ openFaceUnion F)
    (hsub : positiveSupport c ⊆ positiveSupport x)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • c + b • x ∈ openFaceUnion F := by
  classical
  rcases eq_or_lt_of_le hb with rfl | hb'
  · have ha' : a = 1 := by linarith
    simpa [ha'] using hc
  · have hn : ∀ i, 0 ≤ (a • c + b • x) i := fun i =>
      add_nonneg (mul_nonneg ha (hc.1 i)) (mul_nonneg hb'.le (hx.1 i))
    have hs : (∑ i, (a • c + b • x) i) = 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hc.2.1, hx.2.1, mul_one]
      exact hab
    have heq : positiveSupport (a • c + b • x) = positiveSupport x := by
      ext i
      simp only [mem_positiveSupport]
      constructor
      · intro hi
        by_contra hxi
        have hx0 : x i = 0 := le_antisymm (le_of_not_gt hxi) (hx.1 i)
        have hc0 : c i = 0 := le_antisymm
          (le_of_not_gt fun hci => hxi ((mem_positiveSupport x i).mp
            (hsub ((mem_positiveSupport c i).mpr hci)))) (hc.1 i)
        simp [hx0, hc0] at hi
      · intro hi
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hc.1 i)) (mul_pos hb' hi)
    exact ⟨hn, hs, heq.symm ▸ hx.2.2⟩

/-- The selected coordinate stars are relatively open, including empty stars. -/
def separatedStar (F : Set (Finset ι)) (T : Finset ι) : Set (openFaceUnion F) :=
  {x | T ∈ F ∧ T.Nonempty ∧ x.val ∈ orderRegion T}

theorem isOpen_separatedStar (F : Set (Finset ι)) (T : Finset ι) :
    IsOpen (separatedStar F T) := by
  by_cases h : T ∈ F ∧ T.Nonempty
  · have heq : separatedStar F T = Subtype.val ⁻¹' orderRegion T := by
      ext x
      simp [separatedStar, h.1, h.2]
    rw [heq]
    exact (isOpen_orderRegion T).preimage continuous_subtypeVal
  · have heq : separatedStar F T = ∅ := by
      ext x
      simp only [separatedStar, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => h ⟨hx.1, hx.2.1⟩
    rw [heq]
    exact isOpen_empty

theorem separatedStars_cover (F : Set (Finset ι)) :
    (⋃ T : Finset ι, separatedStar F T) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  refine ⟨positiveSupport x.val, x.property.2.2,
    positiveSupport_nonempty_of_sum_eq_one x.val x.property.2.1, ?_, ?_⟩
  · intro i hi
    exact (mem_positiveSupport x.val i).mp hi
  · intro i hi j hj
    have hxi := (mem_positiveSupport x.val i).mp hi
    have hxj : x.val j ≤ 0 := le_of_not_gt fun h =>
      hj ((mem_positiveSupport x.val j).mpr h)
    exact lt_of_le_of_lt hxj hxi

def separatedIntersection (F : Set (Finset ι)) (S : Finset (Finset ι)) : Set (ι → ℝ) :=
  {x | x ∈ openFaceUnion F ∧ ∀ T ∈ S, T ∈ F ∧ T.Nonempty ∧ x ∈ orderRegion T}

theorem separatedIntersection_starConvex (F : Set (Finset ι))
    (S : Finset (Finset ι)) (hS : S.Nonempty)
    (hne : (separatedIntersection F S).Nonempty) :
    ∃ c : ι → ℝ, StarConvex ℝ c (separatedIntersection F S) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR, hmax⟩ := S.exists_max_image Finset.card hS
  have hRdata := hx₀.2 R hR
  have hsub : ∀ T ∈ S, T ⊆ R := by
    intro T hT
    rcases orderRegions_nested T R x₀ (hx₀.2 T hT).2.2 hRdata.2.2 with h | h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (hmax T hT)).symm.subset
  let c := restrictedNormalize R x₀
  have hc : c ∈ openFaceUnion F :=
    ⟨restrictedNormalize_nonneg R x₀ hRdata.2.1 hRdata.2.2.1,
      restrictedNormalize_sum R x₀ hRdata.2.1 hRdata.2.2.1,
      (positiveSupport_restrictedNormalize R x₀ hRdata.2.1 hRdata.2.2.1).symm ▸ hRdata.1⟩
  have hcT : ∀ T ∈ S, c ∈ orderRegion T := fun T hT =>
    restrictedNormalize_mem_orderRegion T R x₀ (hsub T hT) hRdata.2.1
      hRdata.2.2.1 (hx₀.2 T hT).2.2
  refine ⟨c, ?_⟩
  intro x hx a b ha hb hab
  have hcsub : positiveSupport c ⊆ positiveSupport x := by
    rw [positiveSupport_restrictedNormalize R x₀ hRdata.2.1 hRdata.2.2.1]
    exact fun i hi => (mem_positiveSupport x i).mpr ((hx.2 R hR).2.2.1 i hi)
  refine ⟨openFaceUnion_segment_mem F c x hc hx.1 hcsub a b ha hb hab, ?_⟩
  intro T hT
  exact ⟨(hx.2 T hT).1, (hx.2 T hT).2.1,
    orderRegion_convex T (hcT T hT) (hx.2 T hT).2.2 ha hb hab⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.separatedStars_cover
#print axioms KingDimcaExperiment.separatedIntersection_starConvex
