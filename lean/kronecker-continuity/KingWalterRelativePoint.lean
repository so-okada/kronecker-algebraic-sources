import KingWalterRelativeExcision
import KingWalterPointObstruction
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! Local relative orientations as actual rational singular homology
classes, with the local connecting map identified by excision. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

theorem relative_connecting_bijective (P : SSetPair.{0}) (n : ℕ)
    [Subsingleton (P.right.homology rationalCoefficients n : ModuleCat ℚ)]
    [Subsingleton (P.right.homology rationalCoefficients (n+1) : ModuleCat ℚ)] :
    Function.Bijective (P.homologyδ rationalCoefficients (n+1) n (by rfl)) := by
  have h₁ : Function.Exact (P.homologyδ rationalCoefficients (n+1) n (by rfl))
      (SSet.homologyMap P.hom rationalCoefficients n) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (P.homology_exact₁ rationalCoefficients (n+1) n (by rfl))
  have h₃ : Function.Exact (P.homologyπ rationalCoefficients (n+1))
      (P.homologyδ rationalCoefficients (n+1) n (by rfl)) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (P.homology_exact₃ rationalCoefficients (n+1) n (by rfl))
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    have hz : P.homologyδ rationalCoefficients (n+1) n (by rfl) (x-y) = 0 := by
      rw [map_sub,hxy,sub_self]
    obtain ⟨t,ht⟩ := (h₃ (x-y)).mp hz
    rw [← ht,Subsingleton.elim t 0,map_zero]
  · intro x
    apply (h₁ x).mp
    let y : (P.right.homology rationalCoefficients n : ModuleCat ℚ) :=
      SSet.homologyMap P.hom rationalCoefficients n x
    exact Subsingleton.elim y 0

theorem contractible_homology_subsingleton (X : TopCat.{0}) [ContractibleSpace X]
    (n : ℕ) (hn : 0 < n) : Subsingleton (Homology X n) := by
  have h (x : Homology X n) : x = 0 := by
    exact (inducedQ_id X n x).symm.trans
      (contractible_image_zero (𝟙 X) n x (positive_to_point X hn x))
  exact ⟨fun x y => (h x).trans (h y).symm⟩

def localRelativeEquiv (X : TopCat.{0}) (U V : Set X)
    (ho : IsOpen U) (hv : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V)
    [ContractibleSpace U] (n : ℕ) (hn : 0 < n) :
    ((relativePair X V).homology rationalCoefficients (n+1) : ModuleCat ℚ) ≃ₗ[ℚ]
      Homology (TopCat.of (U ∩ V : Set X)) n := by
  let P := coverRelativePair X U V
  let e := SSetPair.homologyMap (coverToSmallPair X U V ≫ smallToFullPair X U V)
    rationalCoefficients (n+1)
  let : IsIso e := relative_excision X U V ho hv hc (n+1)
  let : Subsingleton (P.right.homology rationalCoefficients n : ModuleCat ℚ) :=
    contractible_homology_subsingleton (TopCat.of U) n hn
  let : Subsingleton (P.right.homology rationalCoefficients (n+1) : ModuleCat ℚ) :=
    contractible_homology_subsingleton (TopCat.of U) (n+1) (Nat.succ_pos n)
  exact (asIso e).toLinearEquiv.symm.trans
    (LinearEquiv.ofBijective (P.homologyδ rationalCoefficients (n+1) n (by rfl)).hom
      (relative_connecting_bijective P n))

theorem relative_point_rank_one (X : TopCat.{0}) (U V : Set X)
    (ho : IsOpen U) (hv : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V)
    [ContractibleSpace U] (n : ℕ) (hn : 0 < n)
    (hr : SphereRanks (U ∩ V : Set X) n) :
    finrank ℚ ((relativePair X V).homology rationalCoefficients (n+1) : ModuleCat ℚ) = 1 := by
  rw [(localRelativeEquiv X U V ho hv hc n hn).finrank_eq]
  change betti (TopCat.of (U ∩ V : Set X)) n = 1
  rw [hr.2]
  simp [hn.ne']

def relativeCoverProjection (X : TopCat.{0}) (U V : Set X) :
    (subspaceSmallShortComplex X U V rationalCoefficients).X₃ ⟶
      (coverRelativePair X U V).chainComplex rationalCoefficients :=
  (subspaceSmallChainSquare X U V rationalCoefficients).desc
    ((coverRelativePair X U V).chainComplexπ rationalCoefficients) 0
    (by
      rw [comp_zero]
      exact (coverRelativePair X U V).chainComplex_condition rationalCoefficients)

theorem relativeCoverProjection_left (X : TopCat.{0}) (U V : Set X) :
    SSet.chainComplexMap (firstSubspaceToSmall X U V) rationalCoefficients ≫
      relativeCoverProjection X U V =
        (coverRelativePair X U V).chainComplexπ rationalCoefficients := by
  apply (subspaceSmallChainSquare X U V rationalCoefficients).inl_desc

theorem relativeCoverProjection_right (X : TopCat.{0}) (U V : Set X) :
    SSet.chainComplexMap (secondSubspaceToSmall X U V) rationalCoefficients ≫
      relativeCoverProjection X U V = 0 := by
  apply (subspaceSmallChainSquare X U V rationalCoefficients).inr_desc

def relativeMVMap (X : TopCat.{0}) (U V : Set X) :
    subspaceSmallShortComplex X U V rationalCoefficients ⟶
      (coverRelativePair X U V).chainComplexShortComplex rationalCoefficients := by
  refine ShortComplex.homMk (𝟙 _) biprod.fst (relativeCoverProjection X U V) ?_ ?_
  · change (𝟙 _) ≫ SSet.chainComplexMap (TopCat.toSSet.map (overlapSubspace X U V))
      rationalCoefficients = biprod.lift _ (-_) ≫ biprod.fst
    rw [Category.id_comp,biprod.lift_fst]
  · change biprod.fst ≫ (coverRelativePair X U V).chainComplexπ rationalCoefficients =
      biprod.desc _ _ ≫ relativeCoverProjection X U V
    apply biprod.hom_ext'
    · erw [← Category.assoc,biprod.inl_fst,Category.id_comp,← Category.assoc,
        biprod.inl_desc,relativeCoverProjection_left]
    · erw [← Category.assoc,biprod.inr_fst,zero_comp,← Category.assoc,
        biprod.inr_desc,relativeCoverProjection_right]

theorem relative_cover_boundary (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    (subspaceSmallShortExact X U V rationalCoefficients).δ (n+1) n (by simp) =
      HomologicalComplex.homologyMap (relativeCoverProjection X U V) (n+1) ≫
        (coverRelativePair X U V).homologyδ rationalCoefficients (n+1) n := by
  have h := HomologicalComplex.HomologySequence.δ_naturality (relativeMVMap X U V)
    (subspaceSmallShortExact X U V rationalCoefficients)
    ((coverRelativePair X U V).shortExact_chainComplexShortComplex rationalCoefficients)
    (n+1) n (by simp)
  change _ ≫ HomologicalComplex.homologyMap (𝟙 _) n =
    HomologicalComplex.homologyMap (relativeCoverProjection X U V) (n+1) ≫ _ at h
  rwa [HomologicalComplex.homologyMap_id,Category.comp_id] at h

theorem relativeCoverProjection_full (X : TopCat.{0}) (U V : Set X) :
    relativeCoverProjection X U V ≫
      SSetPair.chainComplexMap (coverToSmallPair X U V ≫ smallToFullPair X U V)
        rationalCoefficients =
    smallChainMap X (twoSetFamily X U V) rationalCoefficients ≫
      (relativePair X V).chainComplexπ rationalCoefficients := by
  let P := coverRelativePair X U V
  let Q := relativePair X V
  let e := coverToSmallPair X U V ≫ smallToFullPair X U V
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficients
  have hnat := (((SSetPair.chainComplexFunctorπ (ModuleCat ℚ)).app rationalCoefficients).naturality e).symm
  change P.chainComplexπ rationalCoefficients ≫ SSetPair.chainComplexMap e rationalCoefficients =
    F.map (firstSubspaceToSmall X U V ≫ (smallSingularSimplices X (twoSetFamily X U V)).ι) ≫
      Q.chainComplexπ rationalCoefficients at hnat
  rw [F.map_comp] at hnat
  apply (subspaceSmallChainSquare X U V rationalCoefficients).hom_ext
  · erw [← Category.assoc,relativeCoverProjection_left,← Category.assoc]
    exact hnat
  · erw [← Category.assoc,relativeCoverProjection_right,zero_comp,← Category.assoc,chains_second]
    exact (Q.chainComplex_condition rationalCoefficients).symm

theorem relative_boundary_comparison (X : TopCat.{0}) (U V : Set X)
    (ho : IsOpen U) (hv : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V)
    (n : ℕ) :
    let e := SSetPair.homologyMap (coverToSmallPair X U V ≫ smallToFullPair X U V)
      rationalCoefficients (n+1)
    let : IsIso e := relative_excision X U V ho hv hc (n+1)
    singularMayerVietorisConnectingMap rationalCoefficients X U V ho hv hc n =
      (relativePair X V).homologyπ rationalCoefficients (n+1) ≫ inv e ≫
        (coverRelativePair X U V).homologyδ rationalCoefficients (n+1) n := by
  intro e
  let : IsIso e := relative_excision X U V ho hv hc (n+1)
  let j := smallChainMap X (twoSetFamily X U V) rationalCoefficients
  let p := (relativePair X V).homologyπ rationalCoefficients (n+1)
  let t := HomologicalComplex.homologyMap (relativeCoverProjection X U V) (n+1)
  let d := (coverRelativePair X U V).homologyδ rationalCoefficients (n+1) n
  let M := singularMayerVietorisConnectingMap rationalCoefficients X U V ho hv hc n
  have hj : Epi (HomologicalComplex.homologyMap j (n+1)) := by
    let i := smallChainHomologyIso X (twoSetFamily X U V) rationalCoefficients
      (MayerVietoris.twoSetFamily_open X U V ho hv)
      (MayerVietoris.twoSetFamily_cover X U V hc) (n+1)
    exact (inferInstance : Epi i.hom)
  have hrel : t ≫ e = HomologicalComplex.homologyMap j (n+1) ≫ p := by
    change HomologicalComplex.homologyMap _ _ ≫ HomologicalComplex.homologyMap _ _ =
      HomologicalComplex.homologyMap _ _ ≫ HomologicalComplex.homologyMap _ _
    erw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp,
      relativeCoverProjection_full]
  change M = p ≫ inv e ≫ d
  apply (cancel_epi (HomologicalComplex.homologyMap j (n+1))).mp
  have hsmall : HomologicalComplex.homologyMap j (n+1) ≫ M =
      (subspaceSmallShortExact X U V rationalCoefficients).δ (n+1) n (by simp) :=
    small_inclusion_singularMayerVietorisConnectingMap rationalCoefficients X U V ho hv hc n
  have hb : (subspaceSmallShortExact X U V rationalCoefficients).δ (n+1) n (by simp) =
      t ≫ d := relative_cover_boundary X U V n
  have hcancel : t ≫ d = (t ≫ e) ≫ inv e ≫ d := by simp [Category.assoc]
  have hlast : (t ≫ e) ≫ inv e ≫ d =
      HomologicalComplex.homologyMap j (n+1) ≫ p ≫ inv e ≫ d :=
    (congrArg (fun f => f ≫ inv e ≫ d) hrel).trans
      (Category.assoc (HomologicalComplex.homologyMap j (n+1)) p (inv e ≫ d))
  exact hsmall.trans (hb.trans (hcancel.trans hlast))

theorem relative_local_evaluation (X : TopCat.{0}) (U V : Set X)
    (ho : IsOpen U) (hv : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V)
    [ContractibleSpace U] (n : ℕ) (hn : 0 < n) (z : Homology X (n+1)) :
    mvBoundary X U V ho hv hc n z =
      localRelativeEquiv X U V ho hv hc n hn
        ((relativePair X V).homologyπ rationalCoefficients (n+1) z) := by
  have h := relative_boundary_comparison X U V ho hv hc n
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) z

theorem pointIndex_relative {X : TopCat.{0}} {a : X} {r : ℕ} {δ : TotalDual X}
    (h : pointIndex X a r δ) :
    ∃ η : Dual ℚ ((relativePair X (omitPoint a)).homology rationalCoefficients r : ModuleCat ℚ),
      (∃ z, η z = 1) ∧
      ∀ y, δ r y = η ((relativePair X (omitPoint a)).homologyπ rationalCoefficients r y) := by
  obtain ⟨n,rfl,hn,U,ho,p,rfl,hU,_,hv,η,⟨z,hz⟩,he⟩ := h
  let : ContractibleSpace U := hU
  let e := localRelativeEquiv X U (omitPoint p.val) ho hv (point_cover U p) n hn
  refine ⟨η.comp e.toLinearMap,⟨e.symm z,?_⟩,fun y => ?_⟩
  · change η (e (e.symm z)) = 1
    rw [e.apply_symm_apply,hz]
  · change δ (n+1) y = η (e ((relativePair X (omitPoint p.val)).homologyπ
      rationalCoefficients (n+1) y))
    rw [he y,relative_local_evaluation X U (omitPoint p.val) ho hv (point_cover U p) n hn]

end KingWalterExperiment
