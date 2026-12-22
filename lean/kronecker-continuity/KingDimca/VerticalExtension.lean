import ThomExtension
import DerivativeCAD
import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Vertical extensions

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti MvPolynomial

variable {n m : ℕ}

/-- At a common finite depth the family is closed under differentiation
up to the zero polynomial. Specializing preserves this property. -/
theorem vertical_family_step (P : Fin m → MvPolynomial (Fin (n + 1)) ℝ) :
    ∃ r : ℕ, ∀ q : verticalFamily P r,
      (∀ x, Polynomial.derivative (specializeVertical q.val x) = 0) ∨
        ∃ p : verticalFamily P r, ∀ x,
          Polynomial.derivative (specializeVertical q.val x) = specializeVertical p.val x := by
  classical
  let A := fun i => finSuccEquiv ℝ n (P i)
  let r := Finset.univ.sup fun i => (A i).natDegree
  refine ⟨r, ?_⟩
  intro q
  have hq := q.property
  unfold verticalFamily at hq
  obtain ⟨⟨i, j⟩, _, he⟩ := Finset.mem_image.mp hq
  change Polynomial.derivative^[j.val] (A i) = q.val at he
  have step (x : Fin n → ℝ) : Polynomial.derivative (specializeVertical q.val x) =
      specializeVertical (Polynomial.derivative^[j.val + 1] (A i)) x := by
    rw [Function.iterate_succ_apply', he]
    unfold specializeVertical
    rw [Polynomial.derivative_map]
  by_cases hj : j.val < r
  · have hm : Polynomial.derivative^[j.val + 1] (A i) ∈ verticalFamily P r := by
      unfold verticalFamily
      exact Finset.mem_image.mpr ⟨(i, ⟨j.val + 1, by omega⟩), Finset.mem_univ _, rfl⟩
    exact Or.inr ⟨⟨_, hm⟩, step⟩
  · have le : (A i).natDegree ≤ r := Finset.le_sup (f := fun l => (A l).natDegree)
      (Finset.mem_univ i)
    left
    intro x
    rw [step, Polynomial.iterate_derivative_eq_zero (show (A i).natDegree < j.val + 1 by omega)]
    exact Polynomial.map_zero _

theorem continuous_vertical_eval (q : Polynomial (MvPolynomial (Fin n) ℝ)) :
    Continuous fun z : (Fin n → ℝ) × ℝ => (specializeVertical q z.1).eval z.2 := by
  obtain ⟨p, rfl⟩ := (finSuccEquiv ℝ n).surjective q
  simp only [specializeVertical, polynomial_eval_map_finSuccEquiv, eval₂_id]
  have h : Continuous (fun z : (Fin n → ℝ) × ℝ => (Fin.cons z.2 z.1 : Fin (n + 1) → ℝ)) := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_snd
    | succ j => exact (continuous_apply j).comp continuous_fst
  exact (continuous_eval p).comp h

theorem continuous_eval_pullback {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (p : Y → Polynomial ℝ) (π : Z → Y) (cπ : Continuous π)
    (cp : Continuous (fun z : Y × ℝ => (p z.1).eval z.2)) :
    Continuous (fun z : Z × ℝ => (p (π z.1)).eval z.2) := by
  have c : Continuous (fun z : Z × ℝ => (π z.1, z.2)) :=
    (cπ.comp continuous_fst).prodMk continuous_snd
  have h := cp.comp c
  simpa only [Function.comp_def] using h

/-- Pull back any section of the derivative CAD along a base chart and
extend it over the frontier. The degree bound is shared by all cells. -/
theorem vertical_cad_extension (P : Fin m → MvPolynomial (Fin (n + 1)) ℝ) :
    ∃ r : ℕ, ∀ (X : Type) [TopologicalSpace X] (U : Set X) (f : X → ℝ) (B : Set (Fin n → ℝ))
      (L : Delineation (fun (q : verticalFamily P r) (x : B) => specializeVertical q.val x.val))
      (l : Fin L.count) (q : verticalFamily P r), 0 < L.multiplicity q l →
      Dense U → ∀ (π : X → Fin n → ℝ), Continuous π → ∀ h : MapsTo π U B,
      (∀ x : U, f x.val = L.root l ⟨π x.val, h x.property⟩) →
      (∀ x, specializeVertical q.val (π x) ≠ 0) →
      (∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
        ∃ K : Set ℝ, IsCompact K ∧ MapsTo f (U ∩ W) K) →
      ∃ g : C(X, ℝ), EqOn g f U ∧ ∀ x t, (x, t) ∈ sectionLimits U f ↔ g x = t := by
  obtain ⟨r, hr⟩ := vertical_family_step P
  refine ⟨r, ?_⟩
  intro X inst U f B L l q hq hd π cπ h hf nz bound
  let b := fun x : U => (⟨π x.val, h x.property⟩ : B)
  have cb : Continuous b := (cπ.comp continuous_subtypeVal).subtype_mk _
  refine extend_delineated_section hd (fun (p : verticalFamily P r) x =>
    specializeVertical p.val (π x)) ?_ ?_ (L.comp b cb) l hf q hq nz bound
  · intro p
    exact continuous_eval_pullback (specializeVertical p.val) π cπ (continuous_vertical_eval p.val)
  · intro p
    rcases hr p with z | ⟨s, hs⟩
    · exact Or.inl fun x => z (π x)
    · exact Or.inr ⟨s, fun x => hs (π x)⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.vertical_family_step
#print axioms KingDimcaExperiment.continuous_vertical_eval
#print axioms KingDimcaExperiment.vertical_cad_extension
#print axioms KingDimcaExperiment.continuous_eval_pullback
