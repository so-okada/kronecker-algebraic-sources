import WeakThom
import TauCeti.Geometry.RealAlgebraic.Stack.Delineation

/-! Section 2.1. Limits preserve weak derivative signs. The uniqueness lemma in
`WeakThom` extends sections using TauCeti.Geometry.RealAlgebraic.Stack.Delineation. -/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti Polynomial SignType

variable {X ι : Type} [TopologicalSpace X] {U : Set X} {f : X → ℝ}

/-- The sign on a dense graph can degenerate to zero on either branch
of its closure, but never to opposite strict signs. -/
theorem weak_sign_on_limits (g : X × ℝ → ℝ) (cg : Continuous g)
    (sg : ∀ x ∈ U, ∀ y ∈ U, SignType.sign (g (x, f x)) = SignType.sign (g (y, f y)))
    {x : X} {a b : ℝ} (ha : (x, a) ∈ sectionLimits U f)
    (hb : (x, b) ∈ sectionLimits U f) : sameWeakSign (g (x, a)) (g (x, b)) := by
  by_cases h : ∀ y ∈ U, 0 ≤ g (y, f y)
  · have sub : sectionLimits U f ⊆ {z | 0 ≤ g z} := by
      apply closure_minimal _ (isClosed_le continuous_const cg)
      rintro _ ⟨y, hy, rfl⟩
      exact h y hy
    exact Or.inl ⟨sub ha, sub hb⟩
  · push Not at h
    obtain ⟨y, hy, hn⟩ := h
    have sub : sectionLimits U f ⊆ {z | g z ≤ 0} := by
      apply closure_minimal _ (isClosed_le cg continuous_const)
      rintro _ ⟨z, hz, rfl⟩
      change g (z, f z) ≤ 0
      rw [← sign_nonpos_iff, sg z hz y hy]
      exact sign_nonpos_iff.mpr hn.le
    exact Or.inr ⟨sub ha, sub hb⟩

/-- A delineation of a derivative-closed family controls its own frontier.
It suffices that the polynomial carrying the section stays nonzero.
No local connectedness of the approach to the frontier is required. -/
theorem extend_delineated_section (hd : Dense U) (P : ι → X → Polynomial ℝ)
    (cp : ∀ i, Continuous (fun z : X × ℝ => (P i z.1).eval z.2))
    (step : ∀ i, (∀ x, derivative (P i x) = 0) ∨ ∃ j, ∀ x, derivative (P i x) = P j x)
    (L : Delineation (fun i (x : U) => P i x.val)) (l : Fin L.count)
    (hf : ∀ x : U, f x.val = L.root l x)
    (k : ι) (hk : 0 < L.multiplicity k l) (nz : ∀ x, P k x ≠ 0)
    (bound : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ K : Set ℝ, IsCompact K ∧ MapsTo f (U ∩ W) K) :
    ∃ g : C(X, ℝ), EqOn g f U ∧ ∀ x t, (x, t) ∈ sectionLimits U f ↔ g x = t := by
  have zero : sectionLimits U f ⊆ {z | (P k z.1).eval z.2 = 0} := by
    apply closure_minimal _ (isClosed_eq (cp k) continuous_const)
    rintro _ ⟨x, hx, rfl⟩
    change (P k x).eval (f x) = 0
    rw [show f x = L.root l ⟨x, hx⟩ from hf ⟨x, hx⟩]
    exact ((L.multiplicity_pos_iff ⟨x, hx⟩).mp hk).2
  have iter (j : ℕ) : (∀ x, derivative^[j] (P k x) = 0) ∨
      ∃ i, ∀ x, derivative^[j] (P k x) = P i x := by
    induction j with
    | zero => exact Or.inr ⟨k, fun _ => rfl⟩
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      rcases ih with h | ⟨i, hi⟩
      · exact Or.inl fun x => by rw [h x, derivative_zero]
      · simp only [hi]
        exact step i
  refine extend_section_of_unique_limits hd bound ?_
  intro x a b ha hb
  refine weak_thom_unique (P k x) (nz x) (zero ha) (zero hb) ?_
  intro j
  rcases iter j with h | ⟨i, hi⟩
  · rw [h x, eval_zero, eval_zero]
    exact Or.inl ⟨le_rfl, le_rfl⟩
  rw [hi x]
  refine weak_sign_on_limits _ (cp i) ?_ ha hb
  intro y hy z hz
  exact signInvariant_def.mp (L.signInvariant_sectionSet i l)
    (⟨y, hy⟩, f y) (hf ⟨y, hy⟩).symm (⟨z, hz⟩, f z) (hf ⟨z, hz⟩).symm

end KingDimcaExperiment

#print axioms KingDimcaExperiment.weak_sign_on_limits
#print axioms KingDimcaExperiment.extend_delineated_section
