import KingWalterPolePatch
import KingWalterRelativeExcision
import KingWalterRelativeDual
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! A relative lift of the normalized polar class, supported on the
positive zero ray of the suspended bundle. The complement contracts
fiberwise to the south section. Unlike an arbitrary lift of the
absolute incidence class, this lift retains the suspended fiber pairing. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open scoped unitInterval

theorem relative_functional_lift (P : SSetPair.{0}) (r : ℕ)
    (c : Dual ℚ (P.right.homology rationalCoefficients r : ModuleCat ℚ))
    (hc : ∀ z, c (SSet.homologyMap P.hom rationalCoefficients r z) = 0) :
    ∃ η : Dual ℚ (P.homology rationalCoefficients r : ModuleCat ℚ),
      ∀ z, η (P.homologyπ rationalCoefficients r z) = c z := by
  have hExact : Function.Exact (SSet.homologyMap P.hom rationalCoefficients r)
      (P.homologyπ rationalCoefficients r) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (P.homology_exact₂ rationalCoefficients r)
  apply factor_dual (P.homologyπ rationalCoefficients r).hom c
  intro x hx
  obtain ⟨y,hy⟩ := (hExact x).mp hx
  change c x = 0
  rw [← hy]
  exact hc y

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

def poleSouthComplement : Set (poleSpace A) :=
  {p | (p.val.1.2 : V) ≠ 0 ∨ p.val.2 < 0}

theorem pole_south_complement_homotopy :
    Nonempty (TopCat.Homotopy (inclusionQ _ (poleSouthComplement A))
      (inclusionQ _ (poleSouthComplement A) ≫ poleProjection A ≫
        poleMap A (-1) (neg_ne_zero.mpr one_ne_zero))) := by
  let U := poleSouthComplement A
  let u := fun t : I => ((1 - t.val : ℝ) : ℂ)
  let r := fun p : I × U => (1 - p.1.val) * p.2.val.val.2 - p.1.val
  have ht : Continuous (fun p : I × U => p.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hs : Continuous (fun p : I × U => p.2.val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
  have hu : Continuous u :=
    Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtypeVal)
  have hr : Continuous r := ((continuous_const.sub ht).mul hs.snd).sub ht
  let f := fun p : I × U =>
    (scaledVector A (u p.1,p.2.val.val.1),r p)
  have hf : Continuous f := ((scaledVector_continuous A).comp
    ((hu.comp continuous_fst).prodMk hs.fst)).prodMk hr
  have hn (p : I × U) : ((f p).1.2 : V) ≠ 0 ∨ (f p).2 ≠ 0 := by
    by_cases h : p.1.val = 1
    · right
      change r p ≠ 0
      simp [r,h]
    have hp : 0 < 1 - p.1.val := sub_pos.mpr (lt_of_le_of_ne p.1.property.2 h)
    rcases p.2.property with hv | hneg
    · left
      exact smul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') hv
    · right
      have hh : (1 - p.1.val) * p.2.val.val.2 < 0 := mul_neg_of_pos_of_neg hp hneg
      have ht0 := p.1.property.1
      change r p ≠ 0
      dsimp [r]
      linarith
  refine ⟨{ toFun := fun p => ⟨f p,hn p⟩
            continuous_toFun := hf.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro p
    apply Subtype.ext
    change f (0,p) = p.val.val
    apply Prod.ext
    · change (⟨p.val.val.1.1,u 0 • (p.val.val.1.2 : V)⟩ : A.TotalSpace) = p.val.val.1
      have h : u 0 = 1 := by simp [u]
      simp only [h,one_smul]
    · simp [f,r]
  · intro p
    apply Subtype.ext
    change f (1,p) = (coreZero A p.val.val.1.1,-1)
    apply Prod.ext
    · change (⟨p.val.val.1.1,u 1 • (p.val.val.1.2 : V)⟩ : A.TotalSpace) =
        coreZero A p.val.val.1.1
      have h : u 1 = 0 := by simp [u]
      simp only [h,zero_smul,coreZero]
      rfl
    · norm_num [f,r]

theorem pole_south_complement_zero (c : TotalDual (poleSpace A))
    (hc : pullDual (poleMap A (-1) (neg_ne_zero.mpr one_ne_zero)) c = 0) :
    pullDual (inclusionQ _ (poleSouthComplement A)) c = 0 := by
  obtain ⟨h⟩ := pole_south_complement_homotopy A
  rw [pull_homotopic _ _ h,pullDual_comp,pullDual_comp,hc,map_zero,map_zero]

theorem pole_relative_normalization (c : TotalDual (poleSpace A))
    (hc : pullDual (poleMap A (-1) (neg_ne_zero.mpr one_ne_zero)) c = 0) (r : ℕ)
    (hf : ∀ x : Z, ∃ z, c r (inducedQ (poleAt A x) r z) = 1) :
    let P := relativePair (poleSpace A) (poleSouthComplement A)
    ∃ η : Dual ℚ (P.homology rationalCoefficients r : ModuleCat ℚ),
      (∀ z, η (P.homologyπ rationalCoefficients r z) = c r z) ∧
      ∀ x : Z, ∃ z, η (P.homologyπ rationalCoefficients r
        (inducedQ (poleAt A x) r z)) = 1 := by
  intro P
  have he := pole_south_complement_zero A c hc
  obtain ⟨η,hη⟩ := relative_functional_lift P r (c r) (by
    intro z
    have h := DFunLike.congr_fun (congrFun he r) z
    exact h)
  exact ⟨η,hη,fun x => by
    obtain ⟨z,hz⟩ := hf x
    exact ⟨z,(hη _).trans hz⟩⟩

end KingWalterExperiment
