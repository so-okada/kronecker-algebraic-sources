import KroneckerRWEulerOpen

/-! Finiteness for relatively open semialgebraic subsets of a closed model.
The reciprocal of the distance to the deleted set makes the model closed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TorusLocalization
open Set TauCeti Metric KingDimcaExperiment MvPolynomial KroneckerOrdinarySingularEuler

variable {J : Type} [Fintype J] {K U : Set (J → ℝ)}

theorem closed_has_euler (hc : IsClosed K) (hs : IsSemialgebraic K) :
    ∃ n, HasEuler K n :=
  ⟨_,closed_model_admissible hc hs,rfl⟩

theorem open_has_euler (hc : IsClosed K) (hs : IsSemialgebraic K)
    (ho : IsOpen U) (hu : IsSemialgebraic U) :
    ∃ n, HasEuler (K ∩ U : Set (J → ℝ)) n := by
  rcases Uᶜ.eq_empty_or_nonempty with h | hn
  · rw [compl_empty_iff.mp h, inter_univ]
    exact closed_has_euler hc hs
  let f := fun x : J → ℝ => infDist x Uᶜ
  have cf : Continuous f := continuous_infDist_pt _
  have hit (x : J → ℝ) : f x ≠ 0 ↔ x ∈ U := by
    rw [Ne, show f x = 0 ↔ x ∈ Uᶜ from (ho.isClosed_compl.mem_iff_infDist_zero hn).symm]
    exact not_not
  let Y := {z : J ⊕ Bool → ℝ | z ∘ Sum.inl ∈ K ∧
    z (.inr false) = f (z ∘ Sum.inl) ∧ z (.inr false) * z (.inr true) = 1}
  have cp : Continuous (fun z : J ⊕ Bool → ℝ => z ∘ Sum.inl) :=
    continuous_pi fun i => continuous_apply (Sum.inl i : J ⊕ Bool)
  have cy : IsClosed Y := (hc.preimage cp).inter
    ((isClosed_eq (continuous_apply _) (cf.comp cp)).inter
      (isClosed_eq ((continuous_apply _).mul (continuous_apply _)) continuous_const))
  have sy : IsSemialgebraic Y := by
    have h := isSemialgebraic_eval_eq_zero
      (X (.inr false) * X (.inr true) - C 1 : MvPolynomial (J ⊕ Bool) ℝ)
    convert (hs.preimage_comp Sum.inl).inter
      ((semi_distance_eq hu.compl Sum.inl (X (.inr false))).inter h) using 1
    ext z
    simp [Y,f,sub_eq_zero]
  let A := K ∩ U
  let g := fun x : A => Sum.elim x.val (fun i : Bool => if i then (f x.val)⁻¹ else f x.val)
  have cn (x : A) : f x.val ≠ 0 := (hit _).mpr x.property.2
  have cg : Continuous g := by
    apply continuous_pi
    rintro (i|i)
    · exact (continuous_apply i).comp continuous_subtypeVal
    cases i
    · exact cf.comp continuous_subtypeVal
    · exact (cf.comp continuous_subtypeVal).inv₀ cn
  have hg (x : A) : g x ∈ Y := ⟨x.property.1,rfl,mul_inv_cancel₀ (cn x)⟩
  have hz (z : Y) : f (z.val ∘ Sum.inl) * z.val (.inr true) = 1 :=
    (congrArg (· * z.val (.inr true)) z.property.2.1.symm).trans z.property.2.2
  have nz (z : Y) : f (z.val ∘ Sum.inl) ≠ 0 := left_ne_zero_of_mul_eq_one (hz z)
  let e : A ≃ₜ Y := {
    toFun := fun x => ⟨g x,hg x⟩
    invFun := fun z => ⟨z.val ∘ Sum.inl,z.property.1,(hit _).mp (nz z)⟩
    left_inv := fun _ => rfl
    right_inv := by
      intro z
      apply Subtype.ext
      funext i
      rcases i with i | (_|_)
      · rfl
      · exact z.property.2.1.symm
      · exact inv_eq_of_mul_eq_one_right (hz z)
    continuous_toFun := cg.subtype_mk _
    continuous_invFun := (cp.comp continuous_subtypeVal).subtype_mk _ }
  obtain ⟨n,h⟩ := closed_has_euler cy sy
  exact ⟨n,HasEuler.transfer e h⟩

end TorusLocalization
