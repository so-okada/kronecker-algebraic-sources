import KingWalterSingularSupports

/-! Maps of the two-set short complexes. The pushout controls
the map on small chains, including its compatibility with inclusion. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

theorem comparison_pushout {C : Type*} [Category* C] [Abelian C]
    {W X Y Z W' X' Y' Z' T : C}
    {f : W ⟶ X} {g : W ⟶ Y} {r : X ⟶ Z} {s : Y ⟶ Z}
    {f' : W' ⟶ X'} {g' : W' ⟶ Y'} {r' : X' ⟶ Z'} {s' : Y' ⟶ Z'}
    (p : IsPushout f g r s) (q : IsPushout f' g' r' s')
    (a : W ⟶ W') (b : X ⟶ X') (c : Y ⟶ Y') (u : Z ⟶ T) (v : Z' ⟶ T)
    (hf : a ≫ f' = f ≫ b) (hg : a ≫ g' = g ≫ c)
    (hr : r ≫ u = b ≫ r' ≫ v) (hs : s ≫ u = c ≫ s' ≫ v) :
    ∃ φ : DifferentialGeometry.ShortComplex.pushoutShortComplex p ⟶
        DifferentialGeometry.ShortComplex.pushoutShortComplex q,
      φ.τ₁ = a ∧ φ.τ₃ ≫ v = u := by
  have hw : f ≫ b ≫ r' = g ≫ c ≫ s' := by
    rw [← Category.assoc,← hf,Category.assoc,q.w,← Category.assoc, hg,Category.assoc]
  let d := p.desc (b ≫ r') (c ≫ s') hw
  have h₁ : r ≫ d = b ≫ r' := p.inl_desc _ _ _
  have h₂ : s ≫ d = c ≫ s' := p.inr_desc _ _ _
  have h₃ : d ≫ v = u := by
    apply p.hom_ext
    · rw [← Category.assoc,h₁,Category.assoc,hr]
    · rw [← Category.assoc,h₂,Category.assoc,hs]
  refine ⟨ShortComplex.homMk a (biprod.map b c) d ?_ ?_,rfl,h₃⟩
  · change a ≫ biprod.lift f' (-g') = biprod.lift f (-g) ≫ biprod.map b c
    apply biprod.hom_ext
    · rw [Category.assoc,biprod.lift_fst,Category.assoc,biprod.map_fst,
        ← Category.assoc,biprod.lift_fst,hf]
    · rw [Category.assoc,biprod.lift_snd,Category.assoc,biprod.map_snd,
        ← Category.assoc,biprod.lift_snd,Preadditive.comp_neg,Preadditive.neg_comp,hg]
  · change biprod.map b c ≫ biprod.desc r' s' = biprod.desc r s ≫ d
    apply biprod.hom_ext'
    · rw [← Category.assoc,biprod.inl_map,Category.assoc,biprod.inl_desc,
        ← Category.assoc,biprod.inl_desc,h₁]
    · rw [← Category.assoc,biprod.inr_map,Category.assoc,biprod.inr_desc,
        ← Category.assoc,biprod.inr_desc,h₂]

variable {X Y : TopCat.{0}} {U V : Set X} {S T : Set Y}
  (f : X ⟶ Y) (h : Set.MapsTo f U S) (k : Set.MapsTo f V T)

def restrictQ (h : Set.MapsTo f U S) : TopCat.of U ⟶ TopCat.of S :=
  TopCat.ofHom ⟨fun p => ⟨f p.val,h p.property⟩,
    (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _⟩

abbrev chainsQ := (singularChainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficients

theorem chains_first (X : TopCat.{0}) (U V : Set X) :
    SSet.chainComplexMap (firstSubspaceToSmall X U V) rationalCoefficients ≫
      smallChainMap X (twoSetFamily X U V) rationalCoefficients = chainsQ.map (inclusionQ X U) := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficients
  change F.map _ ≫ F.map _ = F.map (TopCat.toSSet.map (inclusionQ X U))
  rw [← Functor.map_comp,firstSubspaceToSmall_ι]
  rfl

theorem chains_second (X : TopCat.{0}) (U V : Set X) :
    SSet.chainComplexMap (secondSubspaceToSmall X U V) rationalCoefficients ≫
      smallChainMap X (twoSetFamily X U V) rationalCoefficients = chainsQ.map (inclusionQ X V) := by
  let F := (SSet.chainComplexFunctor (ModuleCat ℚ)).obj rationalCoefficients
  change F.map _ ≫ F.map _ = F.map (TopCat.toSSet.map (inclusionQ X V))
  rw [← Functor.map_comp,secondSubspaceToSmall_ι]
  rfl

theorem cover_chain_comparison :
    ∃ φ : subspaceSmallShortComplex X U V rationalCoefficients ⟶
        subspaceSmallShortComplex Y S T rationalCoefficients,
      φ.τ₁ = chainsQ.map (restrictQ f (h.inter_inter k)) ∧
      φ.τ₃ ≫ smallChainMap Y (twoSetFamily Y S T) rationalCoefficients =
        smallChainMap X (twoSetFamily X U V) rationalCoefficients ≫ chainsQ.map f := by
  apply comparison_pushout (subspaceSmallChainSquare X U V rationalCoefficients)
    (subspaceSmallChainSquare Y S T rationalCoefficients)
    (chainsQ.map (restrictQ f (h.inter_inter k))) (chainsQ.map (restrictQ f h))
    (chainsQ.map (restrictQ f k))
  · change chainsQ.map _ ≫ chainsQ.map (subspaceInclusion Y (show S ∩ T ⊆ S from Set.inter_subset_left)) =
      chainsQ.map (subspaceInclusion X (show U ∩ V ⊆ U from Set.inter_subset_left)) ≫ chainsQ.map _
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl
  · change chainsQ.map _ ≫ chainsQ.map (subspaceInclusion Y (show S ∩ T ⊆ T from Set.inter_subset_right)) =
      chainsQ.map (subspaceInclusion X (show U ∩ V ⊆ V from Set.inter_subset_right)) ≫ chainsQ.map _
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl
  · rw [← Category.assoc,chains_first,chains_first]
    change chainsQ.map (inclusionQ X U) ≫ chainsQ.map f =
      chainsQ.map (restrictQ f h) ≫ chainsQ.map (inclusionQ Y S)
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl
  · rw [← Category.assoc,chains_second,chains_second]
    change chainsQ.map (inclusionQ X V) ≫ chainsQ.map f =
      chainsQ.map (restrictQ f k) ≫ chainsQ.map (inclusionQ Y T)
    rw [← Functor.map_comp,← Functor.map_comp]
    rfl

end KingWalterExperiment
