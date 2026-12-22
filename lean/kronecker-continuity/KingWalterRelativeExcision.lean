import KingWalterMVChain
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! Excision for the actual rational singular relative homology.
The small-chain cover is a pushout; taking the relative cokernels
gives a chain isomorphism before passing to the ambient space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

theorem relative_pushout_iso {C : Type*} [Category* C] [Abelian C]
    {W X Y Z A B : C} {f : W ⟶ X} {g : W ⟶ Y} {r : X ⟶ Z} {s : Y ⟶ Z}
    (sq : IsPushout f g r s) {p : X ⟶ A} {q : Z ⟶ B}
    (hp₀ : f ≫ p = 0) (hq₀ : s ≫ q = 0)
    (hp : IsColimit (CokernelCofork.ofπ p hp₀))
    (hq : IsColimit (CokernelCofork.ofπ q hq₀))
    (e : A ⟶ B) (he : p ≫ e = r ≫ q) : IsIso e := by
  let d := sq.desc p 0 (by rw [hp₀,comp_zero])
  have hd₁ : r ≫ d = p := sq.inl_desc _ _ _
  have hd₂ : s ≫ d = 0 := sq.inr_desc _ _ _
  obtain ⟨v,hv⟩ := CokernelCofork.IsColimit.desc' hq d hd₂
  have hv' : q ≫ v = d := hv
  have : Epi p := Cofork.IsColimit.epi hp
  have : Epi q := Cofork.IsColimit.epi hq
  refine ⟨⟨v,?_,?_⟩⟩
  · apply (cancel_epi p).mp
    rw [← Category.assoc,he,Category.assoc,hv',hd₁,Category.comp_id]
  · apply (cancel_epi q).mp
    rw [← Category.assoc,hv',Category.comp_id]
    apply sq.hom_ext
    · rw [← Category.assoc,hd₁,he]
    · rw [← Category.assoc,hd₂,zero_comp,hq₀]

theorem singular_inclusion_mono (X : TopCat.{0}) (U : Set X) :
    Mono (TopCat.toSSet.map (inclusionQ X U)) := by
  change Mono (TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(U,X))))
  rw [← singularSubspaceIso_hom_ι X U]
  infer_instance

abbrev relativePair (X : TopCat.{0}) (U : Set X) : SSetPair.{0} := by
  letI := singular_inclusion_mono X U
  exact SSetPair.of (TopCat.toSSet.map (inclusionQ X U))

abbrev overlapSubspace (X : TopCat.{0}) (U V : Set X) :=
  subspaceInclusion X (show U ∩ V ⊆ U from Set.inter_subset_left)

abbrev coverRelativePair (X : TopCat.{0}) (U V : Set X) : SSetPair.{0} := by
  haveI := singular_inclusion_mono X (U ∩ V)
  have h : TopCat.toSSet.map (overlapSubspace X U V) ≫
      TopCat.toSSet.map (inclusionQ X U) =
        TopCat.toSSet.map (inclusionQ X (U ∩ V)) := by
    rw [← Functor.map_comp]
    rfl
  letI := mono_of_mono_fac h
  exact SSetPair.of (TopCat.toSSet.map (overlapSubspace X U V))

abbrev smallRelativePair (X : TopCat.{0}) (U V : Set X) : SSetPair.{0} := by
  haveI := singular_inclusion_mono X V
  have h : secondSubspaceToSmall X U V ≫ (smallSingularSimplices X (twoSetFamily X U V)).ι =
      TopCat.toSSet.map (inclusionQ X V) := secondSubspaceToSmall_ι X U V
  letI : Mono (secondSubspaceToSmall X U V) := mono_of_mono_fac h
  exact SSetPair.of (secondSubspaceToSmall X U V)

theorem relative_chain_map_natural {P Q : SSetPair.{0}}
    (a : P.left ⟶ Q.left) (b : P.right ⟶ Q.right)
    (h : a ≫ Q.hom = P.hom ≫ b) :
    P.chainComplexπ rationalCoefficients ≫ SSetPair.chainComplexMap (SSetPair.homMk (X := P) (Y := Q) a b h) rationalCoefficients =
      SSet.chainComplexMap b rationalCoefficients ≫ Q.chainComplexπ rationalCoefficients := by
  exact (((SSetPair.chainComplexFunctorπ (ModuleCat ℚ)).app rationalCoefficients).naturality
    (SSetPair.homMk (X := P) (Y := Q) a b h)).symm

def relativeShortMap {P Q : SSetPair.{0}}
    (a : P.left ⟶ Q.left) (b : P.right ⟶ Q.right)
    (h : a ≫ Q.hom = P.hom ≫ b) :
    P.chainComplexShortComplex rationalCoefficients ⟶ Q.chainComplexShortComplex rationalCoefficients := by
  refine ShortComplex.homMk (SSet.chainComplexMap a rationalCoefficients)
    (SSet.chainComplexMap b rationalCoefficients)
    (SSetPair.chainComplexMap (SSetPair.homMk (X := P) (Y := Q) a b h) rationalCoefficients) ?_ ?_
  · let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficients
    change F.map a ≫ F.map Q.hom = F.map P.hom ≫ F.map b
    rw [← F.map_comp,← F.map_comp,h]
  · exact (relative_chain_map_natural (P := P) (Q := Q) a b h).symm

theorem relative_connecting_natural {P Q : SSetPair.{0}}
    (a : P.left ⟶ Q.left) (b : P.right ⟶ Q.right)
    (h : a ≫ Q.hom = P.hom ≫ b) (n : ℕ) :
    P.homologyδ rationalCoefficients (n+1) n ≫ SSet.homologyMap a rationalCoefficients n =
      SSetPair.homologyMap (SSetPair.homMk (X := P) (Y := Q) a b h) rationalCoefficients (n+1) ≫
        Q.homologyδ rationalCoefficients (n+1) n := by
  exact HomologicalComplex.HomologySequence.δ_naturality (relativeShortMap (P := P) (Q := Q) a b h)
    (P.shortExact_chainComplexShortComplex rationalCoefficients)
    (Q.shortExact_chainComplexShortComplex rationalCoefficients) (n+1) n (by simp)

abbrev coverToSmallPair (X : TopCat.{0}) (U V : Set X) :
    coverRelativePair X U V ⟶ smallRelativePair X U V :=
  SSetPair.homMk (TopCat.toSSet.map
    (subspaceInclusion X (show U ∩ V ⊆ V from Set.inter_subset_right)))
    (firstSubspaceToSmall X U V) (subspaceSmallSquare X U V).w.symm

abbrev smallToFullPair (X : TopCat.{0}) (U V : Set X) :
    smallRelativePair X U V ⟶ relativePair X V :=
  SSetPair.homMk (𝟙 _) (smallSingularSimplices X (twoSetFamily X U V)).ι (by
    exact (Category.id_comp (TopCat.toSSet.map (inclusionQ X V))).trans
      (secondSubspaceToSmall_ι X U V).symm)

theorem relative_cover_small_iso (X : TopCat.{0}) (U V : Set X) :
    IsIso (SSetPair.chainComplexMap (coverToSmallPair X U V) rationalCoefficients) := by
  let P := coverRelativePair X U V
  let Q := smallRelativePair X U V
  exact relative_pushout_iso (subspaceSmallChainSquare X U V rationalCoefficients)
    (P.chainComplex_condition rationalCoefficients) (Q.chainComplex_condition rationalCoefficients)
    (P.isColimitCokernelCoforkChainComplex rationalCoefficients)
    (Q.isColimitCokernelCoforkChainComplex rationalCoefficients)
    (SSetPair.chainComplexMap (coverToSmallPair X U V) rationalCoefficients)
    (relative_chain_map_natural (P := P) (Q := Q) _ _ (subspaceSmallSquare X U V).w.symm)

theorem relative_small_full_quasiIso (X : TopCat.{0}) (U V : Set X)
    (ho : IsOpen U) (hv : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V) :
    QuasiIso (SSetPair.chainComplexMap (smallToFullPair X U V) rationalCoefficients) := by
  let P := smallRelativePair X U V
  let Q := relativePair X V
  let φ := relativeShortMap (P := P) (Q := Q) (𝟙 _)
    (smallSingularSimplices X (twoSetFamily X U V)).ι (by
      exact (Category.id_comp (TopCat.toSSet.map (inclusionQ X V))).trans
        (secondSubspaceToSmall_ι X U V).symm)
  have h₁ : QuasiIso φ.τ₁ := by
    let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficients
    change QuasiIso (F.map (𝟙 (TopCat.toSSet.obj (TopCat.of V))))
    rw [F.map_id]
    infer_instance
  have h₂ : QuasiIso φ.τ₂ := quasiIso_smallChainMap X (twoSetFamily X U V) rationalCoefficients
    (MayerVietoris.twoSetFamily_open X U V ho hv) (MayerVietoris.twoSetFamily_cover X U V hc)
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    (P.shortExact_chainComplexShortComplex rationalCoefficients)
    (Q.shortExact_chainComplexShortComplex rationalCoefficients) h₁ h₂

theorem relative_excision (X : TopCat.{0}) (U V : Set X)
    (ho : IsOpen U) (hv : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V) (n : ℕ) :
    IsIso (SSetPair.homologyMap (coverToSmallPair X U V ≫ smallToFullPair X U V)
      rationalCoefficients n) := by
  rw [SSetPair.homologyMap_comp]
  let := relative_cover_small_iso X U V
  let := relative_small_full_quasiIso X U V ho hv hc
  have : IsIso (SSetPair.homologyMap (coverToSmallPair X U V) rationalCoefficients n) := by
    change IsIso (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (coverToSmallPair X U V) rationalCoefficients) n)
    infer_instance
  have : IsIso (SSetPair.homologyMap (smallToFullPair X U V) rationalCoefficients n) := by
    change IsIso (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (smallToFullPair X U V) rationalCoefficients) n)
    infer_instance
  infer_instance

end KingWalterExperiment
