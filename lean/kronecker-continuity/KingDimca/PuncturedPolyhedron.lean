import FinitePolyhedralHomology

/-!
# Punctured polyhedra

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set KroneckerOrdinarySingularEuler
variable {ι : Type} [Fintype ι] (K : PreAbstractSimplicialComplex ι)
    (p : polyhedralCarrier K)

def punctureRegion (T : Finset ι) : Set (ι → ℝ) :=
  {x | x ∈ polyhedralCarrier K ∧ ∀ i ∈ T, p.val i < x i}

theorem puncture_center (T : Finset ι) (ht : T.Nonempty)
    (hne : (punctureRegion K p T).Nonempty) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) = 1 ∧
      (∀ i ∈ T, p.val i < c i) ∧ ∀ i ∉ T, c i = 0 := by
  classical
  obtain ⟨x, ⟨hx, hs, _⟩, hp⟩ := hne
  let r := ∑ i ∈ T, x i
  have hr : 0 < r := Finset.sum_pos (fun i hi => (p.property.1 i).trans_lt (hp i hi)) ht
  have hr1 : r ≤ 1 := le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ T) (fun i _ _ => hx i)) hs.le
  refine ⟨fun i => if i ∈ T then x i / r else 0, ?_, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ if i ∈ T then x i / r else 0
    split_ifs
    · exact div_nonneg (hx i) hr.le
    · exact le_rfl
  · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.sum_div]
    exact div_self hr.ne'
  · intro i hi
    simp only [hi, ↓reduceIte]
    exact (hp i hi).trans_le (le_div_iff₀ hr |>.mpr (mul_le_of_le_one_right (hx i) hr1))
  · intro i hi
    simp [hi]

theorem puncture_star (T : Finset ι) (ht : T.Nonempty)
    (hne : (punctureRegion K p T).Nonempty) :
    ∃ c, StarConvex ℝ c (punctureRegion K p T) := by
  obtain ⟨c, hc, hs, hp, hz⟩ := puncture_center K p T ht hne
  refine ⟨c, ?_⟩
  intro x hx a b ha hb hab
  obtain ⟨⟨hn, hsum, hf⟩, hu⟩ := hx
  have hy : (∑ i, (a • c + b • x) i) = 1 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hs, hsum, mul_one, hab]
  have hsub : positiveSupport (a • c + b • x) ⊆ positiveSupport x := by
    intro i hi
    by_contra h
    have hx0 : x i = 0 := le_antisymm
      (le_of_not_gt (fun e => h ((mem_positiveSupport _ _).mpr e))) (hn i)
    have hiT : i ∉ T := fun e => (hu i e).not_ge (hx0.le.trans (p.property.1 i))
    have hh := (mem_positiveSupport _ _).mp hi
    simp [hz i hiT, hx0] at hh
  refine ⟨⟨fun i => add_nonneg (mul_nonneg ha (hc i)) (mul_nonneg hb (hn i)), hy,
    (K.isRelLowerSet_faces hf).2 hsub (positiveSupport_nonempty_of_sum_eq_one _ hy)⟩, ?_⟩
  intro i hi
  change p.val i < a * c i + b * x i
  rcases eq_or_lt_of_le ha with rfl | h
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hu i hi
  · have h₁ := mul_lt_mul_of_pos_left (hp i hi) h
    have h₂ := mul_le_mul_of_nonneg_left (hu i hi).le hb
    nlinarith [congrArg (fun r : ℝ => r * p.val i) hab]

#print axioms KingDimcaExperiment.puncture_center
#print axioms KingDimcaExperiment.puncture_star

def abovePoint (i : ι) : Set (({p}ᶜ : Set (polyhedralCarrier K))) :=
  {x | p.val i < x.val.val i}

theorem abovePoint_cover : (⋃ i, abovePoint K p i) = univ := by
  apply eq_univ_of_forall
  intro x
  by_contra h
  have hle (i : ι) : x.val.val i ≤ p.val i :=
    le_of_not_gt fun hi => h (mem_iUnion.mpr ⟨i, hi⟩)
  apply x.property
  change x.val = p
  apply Subtype.ext
  funext i
  apply le_antisymm (hle i)
  by_contra! hi
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hle j)
    ⟨i, Finset.mem_univ i, hi⟩
  rw [x.val.property.2.1, p.property.2.1] at hlt
  exact lt_irrefl _ hlt

theorem region_ne (T : Finset ι) (ht : T.Nonempty) (x : punctureRegion K p T) :
    (⟨x.val, x.property.1⟩ : polyhedralCarrier K) ≠ p := by
  intro h
  obtain ⟨i, hi⟩ := ht
  have he : x.val = p.val := congrArg Subtype.val h
  exact (x.property.2 i hi).ne (congrFun he.symm i)

def abovePointIntersection (T : Finset ι) (ht : T.Nonempty) :
    (⋂ i ∈ T, abovePoint K p i) ≃ₜ punctureRegion K p T where
  toFun x := ⟨x.val.val.val, x.val.val.property, fun i hi =>
    mem_iInter.mp (mem_iInter.mp x.property i) hi⟩
  invFun x := ⟨⟨⟨x.val, x.property.1⟩, region_ne K p T ht x⟩,
    mem_iInter.mpr fun i => mem_iInter.mpr fun hi => x.property.2 i hi⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun := ((continuous_subtypeVal.subtype_mk _).subtype_mk _).subtype_mk _

theorem punctured_polyhedron_admissible :
    Admissible (TopCat.of ({p}ᶜ : Set (polyhedralCarrier K))) := by
  refine admissible_of_finite_good_open_cover _ (abovePoint K p) ?_ (abovePoint_cover K p) ?_
  · intro i
    exact isOpen_lt continuous_const
      ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_subtypeVal))
  · intro T ht
    let e := abovePointIntersection K p T ht
    by_cases hn : (punctureRegion K p T).Nonempty
    · obtain ⟨c, hc⟩ := puncture_star K p T ht hn
      let : ContractibleSpace (punctureRegion K p T) := hc.contractibleSpace hn
      exact Or.inr e.contractibleSpace
    · exact Or.inl ⟨fun x => hn ⟨(e x).val, (e x).property⟩⟩

end KingDimcaExperiment
#print axioms KingDimcaExperiment.abovePoint_cover
#print axioms KingDimcaExperiment.punctured_polyhedron_admissible
