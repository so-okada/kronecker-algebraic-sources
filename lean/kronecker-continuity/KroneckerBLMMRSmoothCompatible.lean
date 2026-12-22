import KroneckerBLMMRSmoothQuadratic

/-!
# A transverse projection preserving a linear incidence condition

Split J and its composition with the quotient by B. Correct the
first splitting by the second on the residual x − J F x. The new
projection onto the image of J preserves B.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Filter
open scoped Topology ContDiff

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ E]

theorem compatible_splitting (J : V →L[ℂ] E) (B : Submodule ℂ E) :
    ∃ F : E →L[ℂ] V, (∀ v, J (F (J v)) = J v) ∧ ∀ x ∈ B, J (F x) ∈ B := by
  obtain ⟨s,hs⟩ := KingWalterExperiment.linear_splitting J.toLinearMap
  let Q := B.mkQ
  obtain ⟨t,ht⟩ := KingWalterExperiment.linear_splitting (Q.comp J.toLinearMap)
  let F := s + t.comp (Q - Q.comp (J.toLinearMap.comp s))
  have h (v : V) : J (s (J v)) = J v := hs v
  have h' (v : V) : Q (J (t (Q (J v)))) = Q (J v) := ht v
  refine ⟨LinearMap.toContinuousLinearMap F,?_,?_⟩
  · intro v
    change J (s (J v) + t (Q (J v) - Q (J (s (J v))))) = J v
    rw [h,sub_self,map_zero,add_zero,h]
  · intro x hx
    have hQ (v : E) : Q v = 0 ↔ v ∈ B := by
      unfold Q
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hx' : Q x = 0 := (hQ x).mpr hx
    change J (s x + t (Q x - Q (J (s x)))) ∈ B
    apply (hQ _).mp
    rw [hx',zero_sub,map_neg,map_add,map_neg,map_add,map_neg,h',add_neg_cancel]

private def restrictQuadratic (A : E →L[ℂ] E →L[ℂ] E) (B : Submodule ℂ E)
    (h : ∀ x ∈ B, ∀ y ∈ B, A x y ∈ B) : B →L[ℂ] B →L[ℂ] B :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : B => LinearMap.toContinuousLinearMap
        (((A x.val).toLinearMap.comp B.subtype).codRestrict B (fun y => h _ x.property _ y.property))
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro z
        exact Subtype.ext (show A (x.val+y.val) z.val = A x.val z.val + A y.val z.val by
          rw [map_add,add_apply])
      map_smul' := by
        intro c x
        apply ContinuousLinearMap.ext
        intro z
        exact Subtype.ext (show A (c • x.val) z.val = c • A x.val z.val by rw [map_smul,smul_apply]) }

theorem quadratic_preserves (A : E →L[ℂ] E →L[ℂ] E) (B : Submodule ℂ E)
    (h : ∀ x ∈ B, ∀ y ∈ B, A x y ∈ B)
    (r : E → E) (he : ∀ᶠ x in 𝓝 0, r (x + A x x) = x) :
    ∀ᶠ x in 𝓝 (0 : E), x ∈ B → r x ∈ B := by
  let : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  let a := restrictQuadratic A B h
  obtain ⟨s,hs,h0,hi,_⟩ := analytic_quadratic_inverse a
  have ht : Tendsto (fun x : B => (s x).val) (𝓝 0) (𝓝 0) := by
    have ht' : Tendsto s (𝓝 0) (𝓝 0) := by
      have hh := hs.continuousAt.tendsto
      rwa [h0] at hh
    exact (continuous_subtypeVal.tendsto _).comp ht'
  have hb : ∀ᶠ x in 𝓝 (0 : B), r x.val ∈ B := by
    filter_upwards [ht.eventually he,hi] with x h₁ h₂
    have heq : (s x).val + A (s x).val (s x).val = x.val := congrArg Subtype.val h₂
    rw [← heq,h₁]
    exact (s x).property
  obtain ⟨ε,hε,hb'⟩ := Metric.mem_nhds_iff.mp hb
  filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with x hx
  intro hxB
  exact hb' (show (⟨x,hxB⟩ : B) ∈ Metric.ball 0 ε from hx)

end BLMMRPrimitive.Flags
end
