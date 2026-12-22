import SpatialChart
import VerticalExtension

/-!
# Families of coordinate charts

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open TauCeti MvPolynomial

variable {n m : ℕ}

/-- Keep the last base coordinate as the parameter and reserve the
first coordinate of the full CAD for the line variable. -/
def chartPolynomial (v : Fin (n + 1) → ℝ)
    (p : MvPolynomial (Fin (n + 1)) (Polynomial ℝ)) :
    MvPolynomial (Fin (n + 1 + 1)) ℝ :=
  (finSuccEquiv ℝ (n + 1)).symm (spatialLine
    (Polynomial.eval₂RingHom C (X (Fin.last n)))
    (Fin.cons 0 (fun i : Fin n => X i.castSucc)) (fun i => C (v i)) p)

/-- Vertical specialization commutes with the chart substitution. -/
theorem specialize_chartPolynomial (v : Fin (n + 1) → ℝ)
    (p : MvPolynomial (Fin (n + 1)) (Polynomial ℝ)) (x : Fin (n + 1) → ℝ) :
    specializeVertical (finSuccEquiv ℝ (n + 1) (chartPolynomial v p)) x =
      spatialLine (Polynomial.evalRingHom (x (Fin.last n)))
        (Fin.cons 0 (fun i : Fin n => x i.castSucc)) v p := by
  unfold chartPolynomial
  rw [AlgEquiv.apply_symm_apply]
  let φ : Polynomial ℝ →+* MvPolynomial (Fin (n + 1)) ℝ :=
    Polynomial.eval₂RingHom C (X (Fin.last n))
  let u : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ :=
    Fin.cons 0 (fun i : Fin n => X i.castSucc)
  have he : (eval x).comp φ = Polynomial.evalRingHom (x (Fin.last n)) := by
    ext <;> simp [φ]
  have hu (i : Fin (n + 1)) : eval x (u i) =
      (Fin.cons 0 (fun j : Fin n => x j.castSucc) : Fin (n + 1) → ℝ) i := by
    cases i using Fin.cases with
    | zero => simp [u]
    | succ j => simp [u]
  change Polynomial.mapRingHom (eval x) (spatialLine φ u (fun i => C (v i)) p) = _
  unfold spatialLine
  have hc : (Polynomial.mapRingHom (eval x)).comp (Polynomial.C.comp φ) =
      Polynomial.C.comp (Polynomial.evalRingHom (x (Fin.last n))) := by
    rw [← he]
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
  rw [map_eval₂Hom, hc]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, hu, eval_C]

theorem specialize_iterated_derivative (q : Polynomial (MvPolynomial (Fin n) ℝ))
    (x : Fin n → ℝ) (k : ℕ) :
    specializeVertical (Polynomial.derivative^[k] q) x =
      Polynomial.derivative^[k] (specializeVertical q x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    unfold specializeVertical
    rw [Polynomial.derivative_map]

/-- On the entire closed ray, at every CAD depth, each member is either
identically nullified or nowhere nullified with one fixed degree. -/
theorem chart_family_degree (P : Fin m → MvPolynomial (Fin (n + 1)) (Polynomial ℝ)) :
    ∃ (v : Fin (n + 1) → ℝ) (b : ℝ), v 0 ≠ 0 ∧ ∀ r : ℕ,
      ∀ q ∈ verticalFamily (fun i => chartPolynomial v (P i)) r,
        (∀ x : Fin (n + 1) → ℝ, b ≤ x (Fin.last n) → specializeVertical q x = 0) ∨
        ∃ d : ℕ, ∀ x : Fin (n + 1) → ℝ, b ≤ x (Fin.last n) →
          specializeVertical q x ≠ 0 ∧ (specializeVertical q x).natDegree = d := by
  classical
  obtain ⟨v, b, hv, h⟩ := simultaneous_line_profile 0 P
  refine ⟨v, b, hv, fun r q hq => ?_⟩
  unfold verticalFamily at hq
  obtain ⟨⟨i, k⟩, _, he⟩ := Finset.mem_image.mp hq
  change Polynomial.derivative^[k.val] (finSuccEquiv ℝ (n + 1)
    (chartPolynomial v (P i))) = q at he
  subst q
  simp only [specialize_iterated_derivative, specialize_chartPolynomial]
  by_cases hi : P i = 0
  · left
    intro x _
    rw [hi, map_zero, Polynomial.iterate_derivative_zero]
  have profile (x : Fin (n + 1) → ℝ) (hx : b ≤ x (Fin.last n)) :=
    h i hi _ hx (Fin.cons 0 (fun j : Fin n => x j.castSucc)) k.val
  by_cases hk : (P i).totalDegree < k.val
  · exact Or.inl fun x hx => (profile x hx).2.mpr hk
  · exact Or.inr ⟨(P i).totalDegree - k.val, fun x hx =>
      ⟨fun e => hk ((profile x hx).2.mp e), (profile x hx).1⟩⟩

/-- Regard the final coordinate of an ordinary sign polynomial as a
polynomial parameter. No assumption on the sign presentation is needed. -/
def withParameter : MvPolynomial (Fin (n + 1)) ℝ →+* MvPolynomial (Fin n) (Polynomial ℝ) :=
  eval₂Hom (C.comp Polynomial.C)
    (Fin.snoc (fun i : Fin n => X i) (C Polynomial.X))

theorem withParameter_eval (p : MvPolynomial (Fin (n + 1)) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    eval₂Hom (Polynomial.evalRingHom t) x (withParameter p) = eval (Fin.snoc x t) p := by
  unfold withParameter
  rw [map_eval₂Hom]
  have he : (eval₂Hom (Polynomial.evalRingHom t) x).comp (C.comp Polynomial.C) =
      RingHom.id ℝ := by
    apply RingHom.ext
    intro y
    simp
  rw [he]
  refine eval₂Hom_congr rfl ?_ rfl
  funext i
  cases i using Fin.lastCases <;> simp

/-- Exact pointwise evaluation, hence preservation of every sign test. -/
theorem chartPolynomial_eval (v : Fin (n + 1) → ℝ) (hv : v 0 ≠ 0)
    (p : MvPolynomial (Fin (n + 1 + 1)) ℝ) (x : Fin (n + 1) → ℝ) (s : ℝ) :
    let z := spatialChart v hv ((s, fun i : Fin n => x i.castSucc), x (Fin.last n))
    eval (Fin.cons s x) (chartPolynomial v (withParameter p)) =
      eval (Fin.snoc z.1 z.2) p := by
  have e := congrArg (fun q : Polynomial ℝ => q.eval s)
    (specialize_chartPolynomial v (withParameter p) x)
  let z := spatialChart v hv ((s, fun i : Fin n => x i.castSucc), x (Fin.last n))
  refine Eq.trans ?_ (withParameter_eval p z.1 z.2)
  refine Eq.trans ?_ (spatialChart_eval v hv (withParameter p)
    (fun i : Fin n => x i.castSucc) s (x (Fin.last n)))
  simpa only [specializeVertical, polynomial_eval_map_finSuccEquiv, eval₂_id] using e

end KingDimcaExperiment

#print axioms KingDimcaExperiment.chartPolynomial
#print axioms KingDimcaExperiment.specialize_chartPolynomial
#print axioms KingDimcaExperiment.specialize_iterated_derivative
#print axioms KingDimcaExperiment.chart_family_degree
#print axioms KingDimcaExperiment.withParameter
#print axioms KingDimcaExperiment.withParameter_eval
#print axioms KingDimcaExperiment.chartPolynomial_eval
