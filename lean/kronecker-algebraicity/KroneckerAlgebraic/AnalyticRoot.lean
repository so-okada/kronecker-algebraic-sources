import KroneckerAlgebraic.PositiveRadius
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
/-! Continuation of a one-sided branch through a simple root for Lemma 5.5. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open Filter
open scoped Topology

/-- The differential of (x,y) ↦ (x,F(x,y)) at a simple root. -/
def rootLinearEquiv (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun z := (z.1, a * z.1 + b * z.2)
  invFun z := (z.1, (z.2 - a * z.1) / b)
  left_inv z := by ext; dsimp; field_simp; ring
  right_inv z := by ext; dsimp; field_simp; ring
  map_add' z w := by
    apply Prod.ext
    · rfl
    · change a * (z.1 + w.1) + b * (z.2 + w.2) =
        (a * z.1 + b * z.2) + (a * w.1 + b * w.2)
      ring
  map_smul' c z := by
    apply Prod.ext
    · rfl
    · change a * (c * z.1) + b * (c * z.2) = c * (a * z.1 + b * z.2)
      ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem linear_pair_decompose (D : (ℝ × ℝ) →L[ℝ] ℝ) (z : ℝ × ℝ) :
    D z = D (1, 0) * z.1 + D (0, 1) * z.2 := by
  have hz : z = z.1 • (1, 0) + z.2 • (0, 1) := by ext <;> simp
  calc
    D z = D (z.1 • (1, 0) + z.2 • (0, 1)) := congrArg D hz
    _ = _ := by rw [map_add, map_smul, map_smul]; simp only [smul_eq_mul]; ring

/-- A simple real-analytic root continues every convergent one-sided root branch. -/
theorem analytic_root_continuation (F : ℝ × ℝ → ℝ) (ρ h : ℝ)
    (hF : AnalyticAt ℝ F (ρ, h)) (hzero : F (ρ, h) = 0)
    (hsimple : fderiv ℝ F (ρ, h) (0, 1) ≠ 0)
    (f : ℝ → ℝ) (hlim : Tendsto f (𝓝[<] ρ) (𝓝 h))
    (hroot : ∀ᶠ x in 𝓝[<] ρ, F (x, f x) = 0) :
    ∃ Φ : ℝ → ℝ, AnalyticAt ℝ Φ ρ ∧ ∀ᶠ x in 𝓝[<] ρ, f x = Φ x := by
  let G : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, F z)
  let D := fderiv ℝ F (ρ, h)
  let e := rootLinearEquiv (D (1, 0)) (D (0, 1)) hsimple
  have hG : AnalyticAt ℝ G (ρ, h) := analyticAt_fst.prod hF
  have he : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod D =
      (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext
    intro z
    apply Prod.ext
    · rfl
    · exact linear_pair_decompose D z
  have hd : HasFDerivAt G (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (ρ, h) := by
    rw [← he]
    exact hasFDerivAt_fst.prodMk hF.differentiableAt.hasFDerivAt
  have hs : HasStrictFDerivAt G (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (ρ, h) := by
    rw [← hd.fderiv]
    exact hG.hasStrictFDerivAt
  let T := hs.toOpenPartialHomeomorph G
  have ht : AnalyticAt ℝ T.symm (ρ, 0) := by
    have hh := T.analyticAt_symm' hs.mem_toOpenPartialHomeomorph_source hG hd.fderiv
    simpa only [T, HasStrictFDerivAt.toOpenPartialHomeomorph_coe, G, hzero] using hh
  let Φ : ℝ → ℝ := fun x => (T.symm (x, 0)).2
  refine ⟨Φ, ?_, ?_⟩
  · have hx : AnalyticAt ℝ (fun x : ℝ => (x, (0 : ℝ))) ρ :=
      analyticAt_id.prod analyticAt_const
    exact analyticAt_snd.comp (ht.comp (f := fun x : ℝ => (x, (0 : ℝ))) hx)
  · have hz : Tendsto (fun x => (x, f x)) (𝓝[<] ρ) (𝓝 (ρ, h)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hlim
    have hi := hz.eventually (T.eventually_left_inverse hs.mem_toOpenPartialHomeomorph_source)
    filter_upwards [hi, hroot] with x hx hr
    have hh := congrArg Prod.snd hx
    simpa only [T, HasStrictFDerivAt.toOpenPartialHomeomorph_coe, G, hr, Φ] using hh.symm

end KroneckerAlgebraic
