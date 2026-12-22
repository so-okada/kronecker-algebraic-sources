import KingWalterPunctureRanks

/-! A nonempty intersection contributes a nonzero degree-zero difference map. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace KingWalterExperiment
open Module KroneckerOrdinarySingularEuler KingDimcaExperiment CategoryTheory AlgebraicTopology
open DifferentialGeometry.Homology

def homologyMapQ {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    Homology X n →ₗ[ℚ] Homology Y n :=
  (((singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)).map f).hom

theorem degree_zero_ne {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X) :
    homologyMapQ f 0 ≠ 0 := by
  let P := TopCat.of Unit
  let g : P ⟶ X := TopCat.ofHom ⟨fun _ => x, continuous_const⟩
  let h : Y ⟶ P := TopCat.ofHom ⟨fun _ => (), continuous_const⟩
  have he : g ≫ f ≫ h = 𝟙 P := rfl
  have hc (v : Homology P 0) :
      homologyMapQ h 0 (homologyMapQ f 0 (homologyMapQ g 0 v)) = v := by
    have hv := congrArg (fun k : P ⟶ P => homologyMapQ k 0 v) he
    simpa [homologyMapQ] using hv
  intro hz
  have hv (v : Homology P 0) : v = 0 := by simpa [hz] using (hc v).symm
  let : Subsingleton (Homology P 0) := ⟨fun v w => (hv v).trans (hv w).symm⟩
  have he' : betti P 0 = 0 := Module.finrank_zero_of_subsingleton
  have hp : betti P 0 = 1 := path_betti_zero P
  omega

theorem difference_zero_ne (X : TopCat.{0}) (U V : Set X) (x : (U ∩ V : Set X)) :
    singularMayerVietorisDifferenceMap rationalCoefficients X U V 0 ≠ 0 := by
  intro h
  let f : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of U :=
    subspaceInclusion X (show U ∩ V ⊆ U from Set.inter_subset_left)
  apply degree_zero_ne f x
  apply LinearMap.ext
  intro v
  exact congrArg Prod.fst (DFunLike.congr_fun h v)

end KingWalterExperiment
