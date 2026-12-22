import KingWalterComplexPath
import KingWalterBallRanks

/-! The homology in the real rank of a positive-rank complex
bundle has a normalized dual generator on the suspended fiber. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

def suspensionPuncture (V : Type) [NormedAddCommGroup V] :
    suspendedFiber V ≃ₜ (Set.univ ∩ {p : V × ℝ | p ≠ 0} : Set (V × ℝ)) where
  toFun p := ⟨p.val,Set.mem_univ _,fun h => p.property.elim
    (fun hv => hv (congrArg Prod.fst h)) (fun ht => ht (congrArg Prod.snd h))⟩
  invFun p := ⟨p.val,by
    by_cases hv : p.val.1 = 0
    · exact Or.inr (fun ht => p.property.2 (Prod.ext hv ht))
    · exact Or.inl hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

theorem suspension_rational_ranks : SphereRanks (suspendedFiber V) (finrank ℝ V) := by
  have hr := punctured_convex_ranks (Set.univ : Set (V × ℝ))
    convex_univ isOpen_univ (Set.mem_univ _)
  rw [finrank_prod,finrank_self] at hr
  exact sphereRanks_homeo (suspensionPuncture V) hr

theorem suspended_generator (hp : 0 < finrank ℝ V) :
    let H := Homology (TopCat.of (suspendedFiber V)) (finrank ℝ V)
    finrank ℚ (Dual ℚ H) = 1 ∧ ∃ μ : Dual ℚ H, ∃ z, μ z = 1 := by
  intro H
  have hs := suspension_rational_ranks V
  let : FiniteDimensional ℚ H := hs.1.1 _
  have hr : finrank ℚ H = 1 := by
    change betti (TopCat.of (suspendedFiber V)) (finrank ℝ V) = 1
    rw [hs.2]
    simp [hp.ne']
  have hu : finrank ℚ (Dual ℚ H) = 1 := by rw [Subspace.dual_finrank_eq,hr]
  refine ⟨hu,?_⟩
  let : Nontrivial H := (Module.finrank_pos_iff (R := ℚ)).mp (by rw [hr]; exact Nat.zero_lt_one)
  obtain ⟨z,hz⟩ := exists_ne (0 : H)
  obtain ⟨μ,hμ⟩ := Projective.exists_dual_ne_zero ℚ hz
  exact ⟨μ,(μ z)⁻¹ • z,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hμ]⟩

end KingWalterExperiment
