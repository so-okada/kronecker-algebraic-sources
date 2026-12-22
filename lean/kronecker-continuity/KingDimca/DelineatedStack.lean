import FamilyMarks
import ThomExtension

/-!
# Stacks over delineated sets

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti

variable {X κ : Type} [TopologicalSpace X] [Finite κ]

/-- Extend all sections. The set of distinct extended values on the
frontier is exactly the common marked fiber, irrespective of the stratum. -/
theorem extend_delineated_stack {U : Set X} (hd : Dense U) (P : κ → X → Polynomial ℝ)
    (cp : ∀ i, Continuous (fun z : X × ℝ => (P i z.1).eval z.2))
    (step : ∀ i, (∀ x, Polynomial.derivative (P i x) = 0) ∨
      ∃ j, ∀ x, Polynomial.derivative (P i x) = P j x)
    (stable : ∀ i x, P i x ≠ 0 → ∀ y, P i y ≠ 0)
    (L : Delineation (fun i (x : U) => P i x.val))
    (θ : Fin L.count → X → ℝ) (ht : ∀ i (x : U), θ i x.val = L.root i x)
    (bound : ∀ i (x : X), ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ K : Set ℝ, IsCompact K ∧ MapsTo (θ i) (U ∩ W) K) :
    ∃ g : Fin L.count → C(X, ℝ), (∀ i, EqOn (g i) (θ i) U) ∧
      (∀ x, Monotone fun i => g i x) ∧
      (∀ x, (range fun i => g i x) = {t | ∃ i, P i x ≠ 0 ∧ (P i x).eval t = 0}) ∧
      ∀ i x t, (x, t) ∈ sectionLimits U (θ i) ↔ g i x = t := by
  have extn (i) : ∃ g : C(X, ℝ), EqOn g (θ i) U ∧
      ∀ x t, (x, t) ∈ sectionLimits U (θ i) ↔ g x = t := by
    obtain ⟨k, hk⟩ := L.exists_multiplicity_pos i
    refine extend_delineated_section hd P cp step L i (ht i) k hk ?_ (bound i)
    intro x
    obtain ⟨y, _, hy⟩ := mem_closure_iff.mp (hd x) univ isOpen_univ (mem_univ _)
    exact stable k y ((L.multiplicity_pos_iff ⟨y, hy⟩).mp hk).1 x
  choose g hg eq using extn
  have mt (x) (hx : x ∈ U) : Monotone fun i => θ i x := by
    have h : (fun i => θ i x) = fun i => L.root i ⟨x, hx⟩ := funext fun i => ht i ⟨x, hx⟩
    rw [h]
    exact (L.strictMono_root _).monotone
  obtain ⟨closed, cross⟩ := derivative_family_marks P cp step stable
  have marks (x) (hx : x ∈ U) (t) :
      (∃ i, P i x ≠ 0 ∧ (P i x).eval t = 0) ↔ ∃ i, θ i x = t := by
    have h : (fun i => θ i x) = fun i => L.root i ⟨x, hx⟩ := funext fun i => ht i ⟨x, hx⟩
    change _ ↔ t ∈ range (fun i => θ i x)
    rw [h, L.range_root]
    exact Iff.rfl
  refine ⟨g, hg, ?_, ?_, eq⟩
  · intro x i j hij
    have sub : U ⊆ {y | g i y ≤ g j y} := by
      intro y hy
      change g i y ≤ g j y
      rw [hg i hy, hg j hy]
      exact mt y hy hij
    exact closure_minimal sub (isClosed_le (g i).continuous (g j).continuous) (hd x)
  · intro x
    refine Eq.trans ?_ (limiting_heights_of_crossings closed cross hd θ marks x)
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

#print axioms KingDimcaExperiment.extend_delineated_stack
