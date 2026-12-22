import KingWalterPoles

/-! A section that avoids zero gives a homotopy of the two lifts.
Thus the difference class is supported on the zero set. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace KingWalterExperiment
open CategoryTheory
open scoped Topology unitInterval

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

variable {X : TopCat.{0}} (q : X ⟶ TopCat.of Z) (s : X → V)

theorem pole_homotopy
    (hs : Continuous (fun x : X => (⟨q x,s x⟩ : A.TotalSpace))) (hn : ∀ x, s x ≠ 0) :
    Nonempty (TopCat.Homotopy (q ≫ poleMap A 1 one_ne_zero)
      (q ≫ poleMap A (-1) (neg_ne_zero.mpr one_ne_zero))) := by
  let u := fun t : I => ((t.val * (1 - t.val) : ℝ) : ℂ)
  let r := fun t : I => 1 - 2 * t.val
  have hu : Continuous u := Complex.continuous_ofReal.comp
    (continuous_subtypeVal.mul (continuous_const.sub continuous_subtypeVal))
  have hr : Continuous r := continuous_const.sub (continuous_const.mul continuous_subtypeVal)
  let v := fun p : I × X =>
    (scaledVector A (u p.1,⟨q p.2,s p.2⟩),r p.1)
  have hv : Continuous v := ((scaledVector_continuous A).comp
    ((hu.comp continuous_fst).prodMk (hs.comp continuous_snd))).prodMk (hr.comp continuous_fst)
  have h (p : I × X) : ((v p).1.2 : V) ≠ 0 ∨ (v p).2 ≠ 0 := by
    by_cases he : r p.1 = 0
    · have he' : p.1.val = 1 / 2 := by unfold r at he; linarith
      have hz : u p.1 ≠ 0 := by unfold u; rw [he']; norm_num
      exact Or.inl (smul_ne_zero hz (hn p.2))
    · exact Or.inr he
  refine ⟨{ toFun := fun p => ⟨v p,h p⟩
            continuous_toFun := hv.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    change v (0,x) = (coreZero A (q x),1)
    have hz : u 0 • s x = 0 := by simp [u]
    exact Prod.ext (congrArg (fun w : V => (⟨q x,w⟩ : A.TotalSpace)) hz) (by simp [v,r])
  · intro x
    apply Subtype.ext
    change v (1,x) = (coreZero A (q x),-1)
    have hz : u 1 • s x = 0 := by simp [u]
    exact Prod.ext (congrArg (fun w : V => (⟨q x,w⟩ : A.TotalSpace)) hz) (by norm_num [v,r])

theorem poleDifference_zero
    (hs : Continuous (fun x : X => (⟨q x,s x⟩ : A.TotalSpace))) (hn : ∀ x, s x ≠ 0)
    (c : TotalDual (poleSpace A)) : pullDual q (poleDifference A c) = 0 := by
  obtain ⟨h⟩ := pole_homotopy A q s hs hn
  rw [poleDifference,LinearMap.sub_apply,map_sub,← pullDual_comp,← pullDual_comp,
    pull_homotopic _ _ h,sub_self]

theorem poleDifference_support
    (hs : Continuous (fun x : X => (⟨q x,s x⟩ : A.TotalSpace)))
    (U : Set X) (hn : ∀ x ∈ U, s x ≠ 0) (c : TotalDual (poleSpace A)) :
    pullDual (inclusionQ X U) (pullDual q (poleDifference A c)) = 0 := by
  rw [← pullDual_comp]
  exact poleDifference_zero A (inclusionQ X U ≫ q) (fun x => s x.val)
    (hs.comp continuous_subtypeVal) (fun x => hn _ x.property) c

end KingWalterExperiment
