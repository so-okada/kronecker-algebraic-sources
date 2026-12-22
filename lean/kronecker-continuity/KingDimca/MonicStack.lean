import MonicSections
import GluedStackProduct

/-!
# Stacks for monic polynomials

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set

variable {X : Type} [TopologicalSpace X] {k n : ℕ}

/-- Continuous ordered extensions, with the limiting set described without
any choice of enumeration at the boundary. -/
theorem extend_monic_stack {U : Set X} (hd : Dense U) (hu : ConnectedApproach U)
    (θ : Fin k → X → ℝ) (ct : ∀ i, ContinuousOn (θ i) U)
    (mt : ∀ x ∈ U, Monotone fun i => θ i x)
    (a : Fin n → X → ℝ) (ha : ∀ l, Continuous (a l))
    (root : ∀ i x, x ∈ U → θ i x ^ n = ∑ l, a l x * θ i x ^ l.val) :
    ∃ g : Fin k → C(X, ℝ), (∀ i, EqOn (g i) (θ i) U) ∧
      (∀ x, Monotone fun i => g i x) ∧
      (∀ i x, g i x ^ n = ∑ l, a l x * g i x ^ l.val) ∧
      (∀ x, (range fun i => g i x) =
        {t | (x, t) ∈ closure (⋃ i, (fun y => (y, θ i y)) '' U)}) ∧
      ∀ i x t, (x, t) ∈ sectionLimits U (θ i) ↔ g i x = t := by
  choose g hg rg eq using fun i => extend_monic_section hd hu (ct i) a ha (root i)
  refine ⟨g, hg, ?_, rg, ?_, eq⟩
  · intro x i j hij
    have sub : U ⊆ {y | g i y ≤ g j y} := by
      intro y hy
      change g i y ≤ g j y
      rw [hg i hy, hg j hy]
      exact mt y hy hij
    exact closure_minimal sub (isClosed_le (g i).continuous (g j).continuous) (hd x)
  · intro x
    ext t
    constructor
    · rintro ⟨i, rfl⟩
      exact closure_mono (subset_iUnion (fun l => (fun y => (y, θ l y)) '' U) i)
        ((eq i x _).mpr rfl)
    · intro ht
      have sub : (⋃ i, (fun y => (y, θ i y)) '' U) ⊆ ⋃ i, sectionLimits U (θ i) := by
        apply iUnion_mono
        exact fun _ => subset_closure
      have h := closure_minimal sub (isClosed_iUnion_of_finite fun _ => isClosed_closure) ht
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact ⟨i, (eq i x t).mp hi⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.extend_monic_stack
