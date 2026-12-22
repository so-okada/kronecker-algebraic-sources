import StableQuotientLocalCompactness
import ExceptionalOrbits
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

/-!
# Embedding exceptional sets

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set OnePoint

theorem exists_proper_height (X : Type) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] : ∃ h : X → ℝ, IsProperMap h := by
  have hg : IsGδ ({∞} : Set (OnePoint X)) := by
    obtain ⟨K, hk, he⟩ := isSigmaCompact_univ (X := X)
    refine isGδ_iff_eq_iInter_nat.mpr ⟨fun n => (((↑) : X → OnePoint X) '' K n)ᶜ,
      fun n => ((hk n).image continuous_coe).isClosed.isOpen_compl, ?_⟩
    rw [← compl_iUnion, ← image_iUnion, he, image_univ, compl_range_coe]
  obtain ⟨u, hu, _, _, _⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ
    isCompact_singleton hg isClosed_empty (disjoint_empty _)
  have hu1 (z : OnePoint X) : z = ∞ ↔ u z = 1 := Set.ext_iff.mp hu z
  have hn (x : X) : 1 - u ↑x ≠ 0 :=
    sub_ne_zero.mpr (fun hx => coe_ne_infty x ((hu1 _).mpr hx.symm))
  let h : X → ℝ := fun x => (1 - u ↑x)⁻¹
  refine ⟨h, isProperMap_iff_isCompact_preimage.mpr
    ⟨(continuous_const.sub (u.continuous.comp continuous_coe)).inv₀ hn, ?_⟩⟩
  intro C hc
  let Z := {z : OnePoint X × ℝ | (1 - u z.1) * z.2 = 1}
  have hz : IsClosed Z := isClosed_eq
    ((continuous_const.sub (u.continuous.comp continuous_fst)).mul continuous_snd) continuous_const
  have hk := ((isCompact_univ.prod hc).inter_right hz).image continuous_fst
  apply isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr
  convert hk using 1
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(↑x, h x), ⟨⟨mem_univ _, hx⟩, mul_inv_cancel₀ (hn x)⟩, rfl⟩
  · rintro ⟨⟨y, r⟩, ⟨⟨_, hr⟩, he⟩, rfl⟩
    change (1 - u y) * r = 1 at he
    have hy : y ≠ ∞ := by
      intro hy
      rw [(hu1 y).mp hy, sub_self, zero_mul] at he
      exact zero_ne_one he
    obtain ⟨x, rfl⟩ := not_not.mp (mt notMem_range_coe_iff.mp hy)
    have hr' : h x = r := mul_left_cancel₀ (hn x) ((mul_inv_cancel₀ (hn x)).trans he.symm)
    exact ⟨x, show h x ∈ C by rwa [hr'], rfl⟩

theorem extend_separation {X Y Z : Type} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] [TietzeExtension.{0, 0} Z]
    {D : Set X} (hd : IsClosed D) {g : X → Y} (hg : Continuous g)
    (he : ∀ x y, g x = g y ↔ x = y ∨ (x ∈ D ∧ y ∈ D))
    (f : D → Z) (hf : Continuous f) (hi : Function.Injective f) :
    ∃ F : X → Y × Z, Continuous F ∧ Function.Injective F := by
  obtain ⟨u, hu⟩ := ContinuousMap.exists_restrict_eq hd (⟨f, hf⟩ : C(D, Z))
  have h (x : D) : u x.val = f x := DFunLike.congr_fun hu x
  refine ⟨fun x => (g x, u x), hg.prodMk u.continuous, ?_⟩
  intro x y hxy
  rcases (he x y).mp (congrArg Prod.fst hxy) with h' | ⟨hx, hy⟩
  · exact h'
  · have hh : u x = u y := congrArg Prod.snd hxy
    exact congrArg Subtype.val (hi ((h ⟨x, hx⟩).symm.trans (hh.trans (h ⟨y, hy⟩))))

#print axioms KingDimcaExperiment.exists_proper_height
#print axioms KingDimcaExperiment.extend_separation

open KroneckerCanonicalStableOrbit

variable {V A : Type} [Fintype V] [Fintype A] (s t : A → V) (d : V → ℕ) (θ : V → ℤ)
local notation "I" => RealRepresentationEntry s t d
local notation "S" => realStableLocus s t d θ
local notation "Q" => space s t d θ

def exceptionalOrbits : Set Q := closureProjection s t d θ '' exceptionalCarrier s t d θ

theorem exceptionalOrbits_closed : IsClosed (exceptionalOrbits s t d θ) :=
  closureProjection_closed s t d θ _ (exceptionalSet_closed s t d θ)

theorem orbit_sigmaCompact : SigmaCompactSpace Q := by
  let : LocallyCompactSpace (S) := (isOpen_realStableLocus s t d θ).locallyCompactSpace
  have hc : Continuous (realProject s t d θ) :=
    (project_continuous s t d θ).comp (stableRealHomeomorph s t d θ).continuous
  have hs : Function.Surjective (realProject s t d θ) :=
    (project_surjective s t d θ).comp (stableRealHomeomorph s t d θ).surjective
  exact isSigmaCompact_univ_iff.mp (hs.range_eq ▸ isSigmaCompact_range hc)

theorem orbit_proper_height : ∃ h : Q → ℝ, IsProperMap h := by
  let := stableOrbit_t2Space s t d θ
  let := stableOrbit_locallyCompactSpace s t d θ
  let := orbit_sigmaCompact s t d θ
  exact exists_proper_height Q

theorem orbit_closedEmbedding_of_exceptional {J : Type}
    (f : exceptionalOrbits s t d θ → J → ℝ) (hf : Continuous f)
    (hi : Function.Injective f) :
    ∃ F : Q → ℝ × ((ℝ × (I → ℝ)) × (J → ℝ)), Topology.IsClosedEmbedding F := by
  let := stableOrbit_t2Space s t d θ
  let := stableOrbit_locallyCompactSpace s t d θ
  let := orbit_sigmaCompact s t d θ
  obtain ⟨g, hg, he⟩ := quotient_regular_coordinates s t d θ
  obtain ⟨u, hu, hui⟩ := extend_separation (exceptionalOrbits_closed s t d θ) hg he f hf hi
  obtain ⟨h, hh⟩ := orbit_proper_height s t d θ
  let F := fun x => (h x, u x)
  have hc : Continuous F := hh.continuous.prodMk hu
  have hp : IsProperMap F := isProperMap_of_comp_of_t2 hc continuous_fst hh
  exact ⟨F, .of_continuous_injective_isClosedMap hc
    (fun _ _ hxy => hui (congrArg Prod.snd hxy)) hp.isClosedMap⟩

#print axioms KingDimcaExperiment.exceptionalOrbits_closed
#print axioms KingDimcaExperiment.orbit_sigmaCompact
#print axioms KingDimcaExperiment.orbit_proper_height
#print axioms KingDimcaExperiment.orbit_closedEmbedding_of_exceptional

open Metric MvPolynomial

variable {σ τ : Type} [Fintype σ]

theorem semi_lower_distance {A : Set (σ → ℝ)} (ha : TauCeti.IsSemialgebraic A)
    (hn : A.Nonempty) (f : σ → τ) (q : MvPolynomial τ ℝ) :
    TauCeti.IsSemialgebraic {x : τ → ℝ | eval x q ≤ infDist (x ∘ f) A} := by
  have hd := TauCeti.isSemialgebraic_setOf_dist_eval_lt
    (fun i => (X (Sum.inl (f i)) : MvPolynomial (τ ⊕ σ) ℝ))
    (fun i => X (Sum.inr i)) (rename Sum.inl q)
  convert ((ha.preimage_comp Sum.inr).compl.union hd.compl).setOf_forall_sumElim using 1
  ext x
  simp [eval_rename, Function.comp_def, or_iff_not_imp_left]
  constructor
  · intro h y hy
    exact h.trans (infDist_le_dist_of_mem hy)
  · intro h
    let : Nonempty A := hn.to_subtype
    rw [infDist_eq_iInf]
    exact le_ciInf fun y => h y.val y.property

theorem semi_distance_eq {A : Set (σ → ℝ)} (ha : TauCeti.IsSemialgebraic A)
    (f : σ → τ) (q : MvPolynomial τ ℝ) :
    TauCeti.IsSemialgebraic {x : τ → ℝ | eval x q = infDist (x ∘ f) A} := by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · simpa only [infDist_empty] using TauCeti.isSemialgebraic_eval_eq_zero q
  have hl := semi_lower_distance ha hn (Sum.inl ∘ f : σ → τ ⊕ Unit) (X (Sum.inr ()))
  have hr := TauCeti.isSemialgebraic_eval_nonneg (R := ℝ)
    (rename (Sum.inl : τ → τ ⊕ Unit) q - X (Sum.inr ()))
  convert (semi_lower_distance ha hn f q).inter
    (hl.compl.union hr).setOf_forall_sumElim using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff, eval_X, eval_rename,
    map_sub, sub_nonneg, Function.comp_def, or_iff_not_imp_left, not_not]
  constructor
  · intro h
    exact ⟨h.le, fun _ hh => hh.trans h.ge⟩
  · rintro ⟨h, hu⟩
    exact le_antisymm h (hu (fun _ => infDist (x ∘ f) A) le_rfl)

#print axioms KingDimcaExperiment.semi_lower_distance
#print axioms KingDimcaExperiment.semi_distance_eq

local notation "B" => exceptionalSet s t d θ
local notation "D" => exceptionalCarrier s t d θ
local notation "K" => closureTransversal s t d θ
local notation "L" => closure ((Subtype.val : S → I → ℝ) ⁻¹' stableTransversal s t d θ)

theorem exceptional_image :
    (fun x : L => x.val.val) '' (D) = B := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    have hk : y ∈ K := hy.choose_spec.1.2.1
    obtain ⟨z, hz, rfl⟩ := hk
    exact ⟨⟨z, hz⟩, hy, rfl⟩

open scoped Classical in
def regularWeight (x : I → ℝ) : ℝ :=
  if (B).Nonempty then infDist x (B) else 1

theorem regularWeight_continuous : Continuous (regularWeight s t d θ) := by
  unfold regularWeight
  split_ifs
  · exact continuous_infDist_pt _
  · exact continuous_const

theorem regularWeight_zero (x : L) :
    regularWeight s t d θ x.val.val = 0 ↔ x ∈ D := by
  unfold regularWeight
  rw [← exceptional_image]
  split_ifs with h
  · have hi : Isometry (fun z : L => z.val.val) := fun _ _ => rfl
    rw [← show (fun z : L => z.val.val) x = x.val.val from rfl, infDist_image hi]
    exact ((exceptionalSet_closed s t d θ).mem_iff_infDist_zero
      (Set.image_nonempty.mp h)).symm
  · exact iff_of_false one_ne_zero (fun hx => h ⟨_, x, hx, rfl⟩)

theorem regularWeight_semi (f : I → τ) (q : MvPolynomial τ ℝ) :
    TauCeti.IsSemialgebraic {x : τ → ℝ | eval x q = regularWeight s t d θ (x ∘ f)} := by
  unfold regularWeight
  split_ifs
  · exact semi_distance_eq (exceptionalSet_semi s t d θ) f q
  · convert TauCeti.isSemialgebraic_eval_eq_zero (q - 1) using 1
    ext x
    simp only [mem_ofPred_eq, map_sub, map_one, sub_eq_zero]

theorem regularCoordinates_graph :
    TauCeti.IsSemialgebraic {z : (I ⊕ Unit) ⊕ I → ℝ |
      z ∘ Sum.inr ∈ K ∧ z (.inl (.inr ())) = regularWeight s t d θ (z ∘ Sum.inr) ∧
      ∀ i, z (.inl (.inl i)) = z (.inl (.inr ())) * z (.inr i)} := by
  let a : (I ⊕ Unit) ⊕ I := .inl (.inr ())
  have hm := TauCeti.IsSemialgebraic.iInter fun i : I =>
    TauCeti.isSemialgebraic_eval_eq_zero (R := ℝ)
      (X (Sum.inl (Sum.inl i)) - X a * X (Sum.inr i))
  convert ((closureTransversal_semi s t d θ).preimage_comp Sum.inr).inter
    ((regularWeight_semi s t d θ Sum.inr (X a)).inter hm) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, eval_X, map_sub, map_mul,
    mem_iInter, sub_eq_zero, a]

#print axioms KingDimcaExperiment.exceptional_image
#print axioms KingDimcaExperiment.regularWeight_continuous
#print axioms KingDimcaExperiment.regularWeight_zero
#print axioms KingDimcaExperiment.regularWeight_semi
#print axioms KingDimcaExperiment.regularCoordinates_graph

def weightedMap (x : L) : I ⊕ Unit → ℝ :=
  Sum.elim (fun i => regularWeight s t d θ x.val.val * x.val.val i)
    (fun _ => regularWeight s t d θ x.val.val)

theorem weightedMap_range :
    TauCeti.IsSemialgebraic (range (weightedMap s t d θ)) := by
  convert (regularCoordinates_graph s t d θ).compl.setOf_forall_sumElim.compl using 1
  ext z
  simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_not]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val.val, ⟨x.val, x.property, rfl⟩, rfl, fun _ => rfl⟩
  · rintro ⟨y, hy, hw, hm⟩
    have hk : y ∈ K := hy
    obtain ⟨v, hv, rfl⟩ := hk
    change z (.inr ()) = regularWeight s t d θ v.val at hw
    refine ⟨⟨v, hv⟩, ?_⟩
    funext i
    cases i with
    | inl i =>
      change regularWeight s t d θ v.val * v.val i = z (.inl i)
      rw [← hw]
      exact (hm i).symm
    | inr u => exact hw.symm

theorem weightedMap_continuous : Continuous (weightedMap s t d θ) := by
  have hc : Continuous (fun x : L => x.val.val) :=
    continuous_subtypeVal.comp continuous_subtypeVal
  have hw := (regularWeight_continuous s t d θ).comp hc
  apply continuous_pi
  intro i
  cases i with
  | inl i => exact hw.mul ((continuous_apply i).comp hc)
  | inr u => exact hw

theorem weightedMap_eq (x y : L) :
    weightedMap s t d θ x = weightedMap s t d θ y ↔ x = y ∨ (x ∈ D ∧ y ∈ D) := by
  constructor
  · intro h
    have hw : regularWeight s t d θ x.val.val = regularWeight s t d θ y.val.val :=
      congrFun h (.inr ())
    by_cases hx : regularWeight s t d θ x.val.val = 0
    · exact Or.inr ⟨(regularWeight_zero s t d θ x).mp hx,
        (regularWeight_zero s t d θ y).mp (hw.symm.trans hx)⟩
    left
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have hi : regularWeight s t d θ x.val.val * x.val.val i =
        regularWeight s t d θ y.val.val * y.val.val i := congrFun h (.inl i)
    rw [← hw] at hi
    exact mul_left_cancel₀ hx hi
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · simp [weightedMap, (regularWeight_zero s t d θ x).mpr hx,
        (regularWeight_zero s t d θ y).mpr hy]

#print axioms KingDimcaExperiment.weightedMap_range
#print axioms KingDimcaExperiment.weightedMap_continuous
#print axioms KingDimcaExperiment.weightedMap_eq

open Topology
local notation "p" => closureProjection s t d θ
local notation "U" => ((exceptionalOrbits s t d θ)ᶜ : Set Q)

theorem regular_preimage (x : L) :
    p x ∈ U ↔ x.val.val ∉ B := by
  change p x ∉ p '' (D) ↔ _
  constructor
  · exact fun h hx => h ⟨x, hx, rfl⟩
  · rintro h ⟨y, hy, he⟩
    apply h
    rw [exceptionalSet_iff, ← he]
    exact (exceptionalSet_iff s t d θ y).mp hy

theorem regular_model :
    TauCeti.IsSemialgebraic (K ∩ (B)ᶜ) ∧ Nonempty ((U) ≃ₜ (K ∩ (B)ᶜ : Set (I → ℝ))) := by
  refine ⟨(closureTransversal_semi s t d θ).inter (exceptionalSet_semi s t d θ).compl, ?_⟩
  let W := p ⁻¹' (U)
  let q : W → (U) := fun x => ⟨p x.val, x.property⟩
  have hq : Continuous q :=
    ((closureProjection_proper s t d θ).continuous.comp continuous_subtypeVal).subtype_mk _
  have hi : Function.Injective q := by
    intro x y h
    exact Subtype.ext (regular_fiber_singleton s t d θ x.val y.val
      ((regular_preimage s t d θ x.val).mp x.property) (congrArg Subtype.val h))
  have hs : Function.Surjective q := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := closureProjection_surjective s t d θ y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hc : IsClosedMap q := by
    intro C hC
    obtain ⟨F, hF, rfl⟩ := IsInducing.subtypeVal.isClosed_iff.mp hC
    convert (closureProjection_closed s t d θ F hF).preimage
      (show Continuous (Subtype.val : (U) → Q) from continuous_subtypeVal) using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, hx, rfl⟩
    · rintro ⟨x, hx, he⟩
      have hu : p x ∈ U := by rw [he]; exact y.property
      exact ⟨⟨x, hu⟩, hx, Subtype.ext he⟩
  have he : IsClosedEmbedding q := .of_continuous_injective_isClosedMap hq hi hc
  have hj : IsEmbedding (fun x : L => x.val.val) :=
    IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hm : (fun x : L => x.val.val) '' W = K ∩ (B)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x.val, x.property, rfl⟩, (regular_preimage s t d θ x).mp hx⟩
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      exact ⟨⟨z, hz⟩, (regular_preimage s t d θ ⟨z, hz⟩).mpr h, rfl⟩
  exact ⟨(he.toIsEmbedding.toHomeomorphOfSurjective hs).symm.trans
    ((hj.homeomorphImage W).trans (Homeomorph.setCongr hm))⟩

end KingDimcaExperiment
#print axioms KingDimcaExperiment.regular_model
