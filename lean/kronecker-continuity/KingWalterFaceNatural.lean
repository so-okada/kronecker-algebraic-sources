import KingWalterFaceDescent
import KingWalterPositivityCriterion

/-! Naturality for all continuous maps, using the actual singular chain map. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

variable {X Y : TopCat.{0}} (q : X ⟶ Y)

def cochainPull (c : AllCochains Y) : AllCochains X :=
  fun n => (c n).comp ((SSet.chainComplexMap (TopCat.toSSet.map q) rationalCoefficients).f n).hom

theorem pull_represents {c : AllCochains Y} {a : TotalDual Y} (hc : RepresentsAll Y c a) :
    RepresentsAll X (cochainPull q c) (pullDual q a) := by
  intro n z
  let φ := SSet.chainComplexMap (TopCat.toSSet.map q) rationalCoefficients
  let ψ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).map φ
  let S := (ratChains X).sc n
  let T := (ratChains Y).sc n
  have he : ShortComplex.homologyMap ψ (S.homologyπ z) =
      T.homologyπ (ShortComplex.cyclesMap ψ z) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.homologyπ_naturality ψ)) z
  have hi : T.iCycles (ShortComplex.cyclesMap ψ z) = ψ.τ₂ (S.iCycles z) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.cyclesMap_i ψ)) z
  change c n (ψ.τ₂ (S.iCycles z)) = a n (ShortComplex.homologyMap ψ (S.homologyπ z))
  rw [he,← hi]
  exact hc n _

theorem simplex_pull (c : AllCochains Y) {n : ℕ} (σ : simplicesQ X n) :
    simplexValue X (cochainPull q c) σ =
      simplexValue Y c ((TopCat.toSSet.map q).app _ σ) := by
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map q) rationalCoefficients σ)) (1 : ℚ)
  exact congrArg (c n) h

theorem face_pull (c d : AllCochains Y) :
    cochainPull q (faceProduct Y c d) = faceProduct X (cochainPull q c) (cochainPull q d) := by
  apply simplex_extQ
  intro n σ
  rw [simplex_pull,simplex_faceProduct,simplex_faceProduct]
  unfold faceValue
  apply Finset.sum_congr rfl
  intro i _
  rw [simplex_pull,simplex_pull]
  have he {k : ℕ} (f : ⦋k⦌ ⟶ ⦋n⦌) :
      (TopCat.toSSet.obj Y).map f.op ((TopCat.toSSet.map q).app _ σ) =
      (TopCat.toSSet.map q).app _ ((TopCat.toSSet.obj X).map f.op σ) :=
    ConcreteCategory.congr_hom ((TopCat.toSSet.map q).naturality f.op).symm σ
  rw [he, he]

theorem singularCup_natural : naturalProduct singularCup := by
  intro A B f a b
  obtain ⟨c,hc⟩ := singular_cochain_exists B a
  obtain ⟨d,hd⟩ := singular_cochain_exists B b
  have h := pull_represents f (cup_represents hc hd)
  rw [face_pull] at h
  exact represents_unique h (cup_represents (pull_represents f hc) (pull_represents f hd))

end KingWalterExperiment
