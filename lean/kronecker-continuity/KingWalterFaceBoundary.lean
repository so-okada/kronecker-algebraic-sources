import KingWalterFaceIntervals

/-! Coboundary and degree sign on the product over all singular degrees. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

variable (X : TopCat.{0})

def cobQ (c : AllCochains X) : AllCochains X :=
  fun n => Nat.casesOn (motive := fun k => Dual ℚ ((ratChains X).X k)) n 0
    (fun k => (c k).comp ((ratChains X).d (k+1) k).hom)

def signQ (c : AllCochains X) : AllCochains X :=
  fun n => (-1 : ℚ)^n • c n

theorem simplex_signQ (c : AllCochains X) {n : ℕ} (σ : simplicesQ X n) :
    simplexValue X (signQ X c) σ = (-1 : ℚ)^n * simplexValue X c σ := rfl

theorem simplex_extQ {c d : AllCochains X}
    (h : ∀ n (σ : simplicesQ X n), simplexValue X c σ = simplexValue X d σ) : c = d := by
  funext n
  suffices e : (ModuleCat.ofHom (c n) : (ratChains X).X n ⟶ rationalCoefficients) =
      ModuleCat.ofHom (d n) from congrArg ModuleCat.Hom.hom e
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have e := h n σ
  unfold simplexValue at e
  change c n (generatorQ X σ x) = d n (generatorQ X σ x)
  have aux (f : ℚ →ₗ[ℚ] ℚ) (t : ℚ) : f t = t * f 1 := by
    simpa only [smul_eq_mul, mul_one] using f.map_smul t (1 : ℚ)
  exact (aux ((c n).comp (generatorQ X σ).hom) x).trans
    ((congrArg (fun t : ℚ => (x : ℚ) * t) e).trans (aux ((d n).comp (generatorQ X σ).hom) x).symm)

end KingWalterExperiment
