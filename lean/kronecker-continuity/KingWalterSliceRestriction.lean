import KingWalterDifferenceEquivalence
import KingWalterDegreeZero

/-! Restriction from the deleted diagonal to the slice with fixed second point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KingDimcaExperiment KroneckerScopedModuli
open scoped ContinuousMap

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def insertPoint (p : X) : TopCat.of (Deleted p) ⟶ TopCat.of (OffDiagonal X) :=
  TopCat.ofHom ⟨fun x => ⟨(x.val,p),x.property⟩,
    (continuous_subtypeVal.prodMk continuous_const).subtype_mk _⟩

theorem homology_bijective_of_triangle (g : TopCat.of X ⟶ TopCat.of Y)
    (e : Y ≃ₕ Z) (f : X ≃ₕ Z) (he : ∀ x, e (g x) = f x) (n : ℕ) :
    Function.Bijective (homologyMapQ g n) := by
  let h : TopCat.of Y ⟶ TopCat.of Z := TopCat.ofHom e.toFun
  let k : TopCat.of X ⟶ TopCat.of Z := TopCat.ofHom f.toFun
  have hh : Function.Bijective (homologyMapQ h n) :=
    (homotopyHomologyIso (X := TopCat.of Y) (Y := TopCat.of Z) e n).toLinearEquiv.bijective
  have hk : Function.Bijective (homologyMapQ k n) :=
    (homotopyHomologyIso (X := TopCat.of X) (Y := TopCat.of Z) f n).toLinearEquiv.bijective
  have hm : g ≫ h = k := by ext x; exact he x
  have hc (x) : homologyMapQ h n (homologyMapQ g n x) = homologyMapQ k n x := by
    rw [← hm]
    simp [homologyMapQ]
  constructor
  · intro x y hxy
    apply hk.1
    rw [← hc,← hc,hxy]
  · intro y
    obtain ⟨x,hx⟩ := hk.2 (homologyMapQ h n y)
    exact ⟨x,hh.1 ((hc x).trans hx)⟩

theorem slice_restriction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Set E) (hb : Convex ℝ B) (ho : IsOpen B) (hz : (0 : E) ∈ B)
    (a : X ≃ₜ B) (p : X) (hp : (a p).val = 0) (n : ℕ) :
    Function.Bijective (homologyMapQ (insertPoint p) n) := by
  obtain ⟨e,f,_,_,h⟩ := difference_chart B hb ho hz a p hp
  exact homology_bijective_of_triangle (insertPoint p) e f h n

theorem quotient_slice_restriction (D : Datum) (hz : Nonzero D) {T : TopCat.{0}}
    (P : Presentation D T) (y : T) :
    ∃ U : Set T, IsOpen U ∧ ∃ h : y ∈ U, ContractibleSpace U ∧
      PunctureRanks (OffDiagonal U) (2 * modelDimension D) ∧
      ∀ n, Function.Bijective (homologyMapQ (insertPoint (⟨y,h⟩ : U)) n) := by
  obtain ⟨M,rfl⟩ := P.quotient.surjective y
  obtain ⟨F,hF⟩ := tangent_splitting D M.val
  obtain ⟨O,B,ho,hm,hb,hz0,hc,a,_,_,_,he,_⟩ := normal_chart D hz P M F hF
  refine ⟨O,ho,hm,a.contractibleSpace_iff.mpr (hc.contractibleSpace ⟨0,hz0⟩),?_,
    slice_restriction B hc hb hz0 a ⟨P.project M,hm⟩ ((he _).mpr rfl)⟩
  rw [← slice_dimension_eq D M F hF hz, ← finrank_real_of_complex]
  exact punctureRanks_homeo (offDiagonalHomeo a) (diagonal_convex_ranks B hc hb hz0)

end KingWalterExperiment
