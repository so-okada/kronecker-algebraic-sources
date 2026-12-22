import KingWalterPolePatch

/-! Replace both poles by lifts of the same section. The lifts
agree off the support of a height function which is one on the zero set. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open scoped unitInterval Topology

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

variable {X : TopCat.{0}} (q : X ⟶ TopCat.of Z) (s : X → V)
  (hs : Continuous (fun x : X => (⟨q x,s x⟩ : A.TotalSpace)))
  (w : C(X,ℝ)) (hw : ∀ x, s x = 0 → w x = 1) (a : ℝ) (ha : a ≠ 0)

def sectionHeight (hs : Continuous (fun x : X => (⟨q x,s x⟩ : A.TotalSpace)))
    (w : C(X,ℝ)) (hw : ∀ x, s x = 0 → w x = 1) (a : ℝ) (ha : a ≠ 0) :
    X ⟶ poleSpace A := by
  have hn (x : X) : s x ≠ 0 ∨ a * w x ≠ 0 := by
    by_cases h : s x = 0
    · exact Or.inr (by rw [hw x h,mul_one]; exact ha)
    · exact Or.inl h
  exact TopCat.ofHom ⟨fun x => ⟨(⟨q x,s x⟩,a * w x),hn x⟩,
    (hs.prodMk (continuous_const.mul w.continuous)).subtype_mk _⟩

theorem height_homotopy :
    ((poleMap A a ha).hom.comp q.hom).Homotopic
      (sectionHeight A q s hs w hw a ha).hom := by
  let u := fun p : I × X => (p.1.val : ℂ)
  let r := fun p : I × X => a * (1 - p.1.val + p.1.val * w p.2)
  have ht : Continuous (fun p : I × X => p.1.val) := continuous_subtypeVal.comp continuous_fst
  have hu : Continuous u := Complex.continuous_ofReal.comp ht
  have hr : Continuous r := continuous_const.mul
    ((continuous_const.sub ht).add (ht.mul (w.continuous.comp continuous_snd)))
  let v := fun p : I × X => (scaledVector A (u p,⟨q p.2,s p.2⟩),r p)
  have hv : Continuous v := ((scaledVector_continuous A).comp
    (hu.prodMk (hs.comp continuous_snd))).prodMk hr
  have hn (p : I × X) : ((v p).1.2 : V) ≠ 0 ∨ (v p).2 ≠ 0 := by
    by_cases he : p.1.val = 0
    · right
      change r p ≠ 0
      simpa [r,he] using ha
    by_cases hz : s p.2 = 0
    · right
      change r p ≠ 0
      simpa [r,hw _ hz] using ha
    · exact Or.inl (smul_ne_zero (show u p ≠ 0 from Complex.ofReal_ne_zero.mpr he) hz)
  refine ⟨{ toFun := fun p => ⟨v p,hn p⟩
            continuous_toFun := hv.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    change v (0,x) = (coreZero A (q x),a)
    have hz : u (0,x) • s x = 0 := by simp [u]
    exact Prod.ext (congrArg (fun z : V => (⟨q x,z⟩ : A.TotalSpace)) hz) (by simp [v,r])
  · intro x
    apply Subtype.ext
    change v (1,x) = (⟨q x,s x⟩,a * w x)
    have hz : u (1,x) • s x = s x := by simp [u]
    exact Prod.ext (congrArg (fun z : V => (⟨q x,z⟩ : A.TotalSpace)) hz) (by simp [v,r])

theorem height_agree (V' : Set X) (hv : ∀ x ∈ V', w x = 0) :
    inclusionQ X V' ≫ sectionHeight A q s hs w hw 1 one_ne_zero =
    inclusionQ X V' ≫ sectionHeight A q s hs w hw (-1) (neg_ne_zero.mpr one_ne_zero) := by
  apply TopCat.ext
  intro x
  apply Subtype.ext
  apply Prod.ext
  · rfl
  change 1 * w x.val = -1 * w x.val
  rw [hv _ x.property,mul_zero,mul_zero]

end KingWalterExperiment
