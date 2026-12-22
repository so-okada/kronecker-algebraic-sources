import KingWalterRelativeDual
import KingWalterMayerVietoris

/-! A class vanishing on a subspace can be represented by a cochain
zero on every singular simplex supported there. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment

abbrev ratChains (X : TopCat.{0}) := (TopCat.toSSet.obj X).chainComplex rationalCoefficients

def inclusionQ (X : TopCat.{0}) (U : Set X) : TopCat.of U ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

def avoids (X : TopCat.{0}) (n : ℕ) (c : Dual ℚ ((ratChains X).X n)) (U : Set X) : Prop :=
  ∀ w, c ((smallChainMap X (fun _ : Unit => U) rationalCoefficients).f n w) = 0

theorem supported_cochain (X : TopCat.{0}) (U : Set X) (n : ℕ) (a : TotalDual X)
    (h : pullDual (inclusionQ X U) a n = 0) :
    ∃ c : Dual ℚ ((ratChains X).X n), RepresentsDual ((ratChains X).sc n) (a n) c ∧
      avoids X n c U := by
  let φ := smallChainMap X (fun _ : Unit => U) rationalCoefficients
  let ψ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).map φ
  have hi : Function.Injective ψ.τ₃ := (ModuleCat.mono_iff_injective _).mp
    (mono_smallChainMap_f X (fun _ : Unit => U) rationalCoefficients _)
  apply relative_representative ψ hi (a n)
  intro v
  change a n (HomologicalComplex.homologyMap φ n v) = 0
  unfold φ
  rw [← singularSubspaceChainIso_inv_inclusion X U rationalCoefficients,
    HomologicalComplex.homologyMap_comp]
  exact DFunLike.congr_fun h
    (HomologicalComplex.homologyMap (singularSubspaceChainIso X U rationalCoefficients).inv n v)

theorem dual_zero_of_chain_cover {S T : ShortComplex (ModuleCat.{0} ℚ)}
    (φ : S ⟶ T) (hs : Function.Surjective (ShortComplex.homologyMap φ))
    (a : Dual ℚ T.homology) (c : Dual ℚ T.X₂) (hc : RepresentsDual T a c)
    (h : ∀ x, c (φ.τ₂ x) = 0) : a = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨u,rfl⟩ := hs v
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective S.homologyπ).mp inferInstance u
  have he : ShortComplex.homologyMap φ (S.homologyπ y) =
      T.homologyπ (ShortComplex.cyclesMap φ y) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.homologyπ_naturality φ)) y
  have hi : T.iCycles (ShortComplex.cyclesMap φ y) = φ.τ₂ (S.iCycles y) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ShortComplex.cyclesMap_i φ)) y
  rw [he,← hc,hi,h]
  rfl

end KingWalterExperiment
