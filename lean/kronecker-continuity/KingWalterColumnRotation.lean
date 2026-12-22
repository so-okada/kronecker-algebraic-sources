import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import KingWalterIncidenceNormal
import KingWalterNormalEquivalence
import KingWalterDiagonalNeighborhood
import KingWalterLocalGenerator

/-! A homotopy of punctured vectors compares the normalized Jacobian with
the identity. Hence the signed column map pulls back every rational linking
class just as the ordinary inclusion does. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace KingWalterExperiment
open scoped unitInterval Topology ContinuousMap
open CategoryTheory AlgebraicTopology KingDimcaExperiment KroneckerOrdinarySingularEuler Module

variable {E K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup K] [NormedSpace ℂ K]

theorem column_rotation {X : Type} [TopologicalSpace X]
    (f g : C(X,nonzeroVectors (E × K)))
    (h : ∀ x, (g x).val = incidenceNormal E K (f x).val) :
    f.Homotopic g := by
  let c := fun t : I => Complex.exp ((t.val : ℂ) * (Real.pi * Complex.I))
  have hc : Continuous c := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_subtypeVal).mul continuous_const)
  let H := fun p : I × X => (c p.1 • (f p.2).val.1,(f p.2).val.2)
  have hF : Continuous (fun p : I × X => (f p.2).val) :=
    continuous_subtypeVal.comp (f.continuous.comp continuous_snd)
  have hH : Continuous H := ((hc.comp continuous_fst).smul hF.fst).prodMk hF.snd
  have hn (p : I × X) : H p ≠ 0 := by
    intro he
    have h₁ : c p.1 • (f p.2).val.1 = 0 := congrArg Prod.fst he
    have h₂ : (f p.2).val.2 = 0 := congrArg Prod.snd he
    have h₀ : c p.1 ≠ 0 := Complex.exp_ne_zero _
    exact (show (f p.2).val ≠ 0 from (f p.2).property.2)
      (Prod.ext ((smul_eq_zero.mp h₁).resolve_left h₀) h₂)
  refine ⟨{ toFun := fun p => ⟨H p,Set.mem_univ _,hn p⟩
            continuous_toFun := hH.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    change H (0,x) = (f x).val
    simp [H,c]
  · intro x
    apply Subtype.ext
    change H (1,x) = (g x).val
    rw [h,incidenceNormal_apply]
    simp [H,c]

theorem column_rotation_homology {X : Type} [TopologicalSpace X]
    (f g : C(X,nonzeroVectors (E × K)))
    (h : ∀ x, (g x).val = incidenceNormal E K (f x).val) (n : ℕ) :
    homologyMapQ (TopCat.ofHom f) n = homologyMapQ (TopCat.ofHom g) n := by
  have ht : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) :=
    Classical.choice (column_rotation f g h)
  let F := (singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)
  have he : F.map (TopCat.ofHom f) = F.map (TopCat.ofHom g) :=
    ht.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℚ ℚ) n
  change (F.map (TopCat.ofHom f)).hom = (F.map (TopCat.ofHom g)).hom
  rw [he]

theorem column_linking (B : Set (E × K)) (hb : Convex ℝ B) (ho : IsOpen B)
    (h0 : (0 : E × K) ∈ B) :
    let U := normalComplement B (ContinuousLinearMap.id ℝ (E × K))
    ∃ f g : C(U,nonzeroVectors (E × K)),
      (∀ x, (f x).val = x.val) ∧ (∀ x, (g x).val = incidenceNormal E K x.val) ∧
      ∀ n, homologyMapQ (TopCat.ofHom g) n = homologyMapQ (TopCat.ofHom f) n ∧
        Function.Bijective (homologyMapQ (TopCat.ofHom g) n) := by
  intro U
  let J := ContinuousLinearMap.id ℝ (E × K)
  obtain ⟨e,he⟩ := normal_equiv B hb ho h0 J J (fun _ => rfl)
  let N := incidenceNormal E K
  have hn (x : U) : N x.val ≠ 0 := by
    intro hx
    exact x.property.2 ((incidenceNormal_involutive E K).injective
      (hx.trans (map_zero N).symm))
  let g : C(U,nonzeroVectors (E × K)) := ⟨fun x => ⟨N x.val,Set.mem_univ _,hn x⟩,
    (N.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  refine ⟨e.toFun,g,he,fun _ => rfl,?_⟩
  intro n
  have h (x : U) : (g x).val = incidenceNormal E K (e.toFun x).val :=
    congrArg N (he x).symm
  have heq := (column_rotation_homology e.toFun g h n).symm
  refine ⟨heq,?_⟩
  rw [heq]
  exact (homotopyHomologyIso (X := TopCat.of U)
    (Y := TopCat.of (nonzeroVectors (E × K))) e n).toLinearEquiv.bijective

end KingWalterExperiment
