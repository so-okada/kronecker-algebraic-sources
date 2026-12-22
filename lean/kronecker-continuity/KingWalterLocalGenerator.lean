import KingWalterSliceRestriction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A local linking class on the complement of the diagonal is determined
by its restriction to one slice. This statement concerns ordinary singular
homology duals on one chart and makes no choice of global orientation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open Module KroneckerOrdinarySingularEuler KroneckerScopedModuli

variable {X : Type} [TopologicalSpace X]

def sliceDual (p : X) (n : ℕ) :
    Dual ℚ (Homology (TopCat.of (OffDiagonal X)) n) →ₗ[ℚ]
    Dual ℚ (Homology (TopCat.of (Deleted p)) n) := (homologyMapQ (insertPoint p) n).dualMap

theorem sliceDual_bijective (p : X) (n : ℕ)
    (h : Function.Bijective (homologyMapQ (insertPoint p) n)) :
    Function.Bijective (sliceDual p n) := by
  let e := LinearEquiv.ofBijective (homologyMapQ (insertPoint p) n) h
  constructor
  · intro f g he
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := h.2 y
    exact DFunLike.congr_fun he x
  · intro f
    refine ⟨f.comp e.symm.toLinearMap,?_⟩
    apply LinearMap.ext
    intro x
    exact congrArg f (e.symm_apply_apply x)

theorem local_linking_generator (D : Datum) (hz : Nonzero D) {T : TopCat.{0}}
    (P : Presentation D T) (y : T) (hd : 0 < modelDimension D) :
    let n := 2 * modelDimension D - 1
    ∃ U : Set T, IsOpen U ∧ ∃ h : y ∈ U, ContractibleSpace U ∧
      finrank ℚ (Dual ℚ (Homology (TopCat.of (OffDiagonal U)) n)) = 1 ∧
      Function.Bijective (sliceDual (⟨y,h⟩ : U) n) ∧
      ∃ z, sliceDual (⟨y,h⟩ : U) n z ≠ 0 := by
  intro n
  obtain ⟨U,ho,h,hc,hr,he⟩ := quotient_slice_restriction D hz P y
  have hq : 2 * modelDimension D = n + 1 := by dsimp [n]; omega
  rw [hq] at hr
  have hs : SphereRanks (OffDiagonal U) n := hr
  have hn : n ≠ 0 := by omega
  let H := Homology (TopCat.of (OffDiagonal U)) n
  let : FiniteDimensional ℚ H := hs.1.1 n
  have h1 : finrank ℚ H = 1 := by
    change betti (TopCat.of (OffDiagonal U)) n = 1
    rw [hs.2]
    simp [hn]
  have h2 : finrank ℚ (Dual ℚ H) = 1 := by rw [Subspace.dual_finrank_eq]; exact h1
  have hi := sliceDual_bijective (⟨y,h⟩ : U) n (he n)
  refine ⟨U,ho,h,hc,h2,hi,?_⟩
  rcases subsingleton_or_nontrivial (Dual ℚ H) with hsub | hnon
  · have hzero : finrank ℚ (Dual ℚ H) = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨z,hz'⟩ := exists_ne (0 : Dual ℚ H)
  exact ⟨z,fun hzero => hz' (hi.1 (hzero.trans (map_zero _).symm))⟩

end KingWalterExperiment
