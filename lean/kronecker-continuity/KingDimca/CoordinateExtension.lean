import SemialgebraicExtension
import SemialgebraicCompactification

/-!
# Extending coordinate functions

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set MvPolynomial TauCeti
variable {σ J : Type} [Fintype σ] [Fintype J] {S A : Set (σ → ℝ)}

omit [Fintype σ] in
theorem scalar_semi_iff {f : (σ → ℝ) → ℝ} :
    IsSemialgebraicOn (fun x (_ : Unit) => f x) A ↔ IsSemialgebraic (scalarGraph A f) := by
  rw [isSemialgebraicOn_iff_graph]
  apply iff_of_eq
  congr 1
  ext z
  rw [mem_preimage_sumArrowEquivProdArrow_graphOn]
  change (_ ∧ _) ↔ (_ ∧ z (.inr ()) = f (z ∘ Sum.inl))
  apply and_congr_right
  intro _
  constructor
  · exact fun h => (congrFun h ()).symm
  · intro h
    funext i
    exact h.symm

def compress (x : ℝ) := (boundedCoordinate x + 3) * (2 : ℝ)⁻¹

theorem compress_injective : Function.Injective compress := by
  intro x y h
  unfold compress at h
  have he : boundedCoordinate x = boundedCoordinate y := by linarith
  simpa only [unboundedCoordinate_boundedCoordinate] using congrArg unboundedCoordinate he

omit [Fintype σ] in
theorem compressed_graph {f : (σ → ℝ) → J → ℝ} (hf : IsSemialgebraicOn f A) (i : J) :
    IsSemialgebraic (scalarGraph A (fun x => compress (f x i))) := by
  have h := ((boundedCoordinates_isSemialgebraicMap J).isSemialgebraicOn
    TauCeti.isSemialgebraic_univ).comp hf (mapsTo_univ _ _)
  apply scalar_semi_iff.mp
  have he := h.eval_comp (fun _ : Unit => (X i + C 3) * C (2 : ℝ)⁻¹)
  simp only [map_mul, map_add, eval_X, eval_C] at he
  exact he

theorem extend_coordinates (hs : IsSemialgebraic S) (ha : IsSemialgebraic A)
    (hc : S ∩ closure A ⊆ A) {f : (σ → ℝ) → J → ℝ}
    (hf : IsSemialgebraicOn f A) (hcont : ContinuousOn f A) :
    ∃ g : (σ → ℝ) → J → ℝ, IsSemialgebraicOn g S ∧ ContinuousOn g S ∧
      ∀ x ∈ A, ∀ y ∈ A, g x = g y ↔ f x = f y := by
  have he (i : J) : ∃ u : (σ → ℝ) → ℝ, EqOn u (fun x => compress (f x i)) A ∧
      ContinuousOn u S ∧ IsSemialgebraic (scalarGraph S u) := by
    have hb : UnitBounds A (fun x => compress (f x i)) := by
      intro x _
      obtain ⟨hl, hr⟩ := abs_lt.mp (abs_boundedCoordinate_lt_one (f x i))
      change compress (f x i) ∈ Icc (1 : ℝ) 2
      unfold compress
      constructor <;> linarith
    have hu : Continuous compress :=
      (continuous_boundedCoordinate.add continuous_const).mul continuous_const
    obtain ⟨u, h₁, h₂, _, h₃⟩ := bounded_semialgebraic_extension hs ha
      (compressed_graph hf i) hb hc (hu.comp_continuousOn
        ((continuous_apply i).comp_continuousOn hcont))
    exact ⟨u, h₁, h₂, h₃⟩
  choose u heq hu hg using he
  refine ⟨fun x i => u i x, IsSemialgebraicOn.pi hs (fun i => scalar_semi_iff.mpr (hg i)),
    continuousOn_pi.mpr hu, ?_⟩
  intro x hx y hy
  constructor
  · intro h
    funext i
    exact compress_injective (((heq i hx).symm.trans (congrFun h i)).trans (heq i hy))
  · intro h
    funext i
    exact (heq i hx).trans ((congrArg compress (congrFun h i)).trans (heq i hy).symm)

#print axioms KingDimcaExperiment.scalar_semi_iff
#print axioms KingDimcaExperiment.compress_injective
#print axioms KingDimcaExperiment.compressed_graph
#print axioms KingDimcaExperiment.extend_coordinates

open Metric

theorem collapse_coordinates (hs : IsSemialgebraic S) (ha : IsSemialgebraic A)
    (hc : S ∩ closure A ⊆ A) :
    ∃ g : (σ → ℝ) → Unit ⊕ σ → ℝ, IsSemialgebraicOn g S ∧ ContinuousOn g S ∧
      ∀ x ∈ S, ∀ y ∈ S, g x = g y ↔ x = y ∨ (x ∈ A ∧ y ∈ A) := by
  have hw : ∃ w : (σ → ℝ) → ℝ, Continuous w ∧
      IsSemialgebraicOn (fun x (_ : Unit) => w x) S ∧ ∀ x ∈ S, w x = 0 ↔ x ∈ A := by
    rcases A.eq_empty_or_nonempty with rfl | hn
    · exact ⟨fun _ => 1, continuous_const, isSemialgebraicOn_const _ hs,
        fun _ _ => iff_of_false one_ne_zero (notMem_empty _)⟩
    refine ⟨fun x => infDist x A, continuous_infDist_pt _, scalar_semi_iff.mpr ?_, ?_⟩
    · convert (hs.preimage_comp Sum.inl).inter
        (semi_distance_eq ha Sum.inl (X (.inr ()))) using 1
      ext z
      simp [scalarGraph]
    · intro x hx
      rw [← mem_closure_iff_infDist_zero hn]
      exact ⟨fun h => hc ⟨hx, h⟩, fun h => subset_closure h⟩
  obtain ⟨w, hw, hs', hz⟩ := hw
  let g := fun x : σ → ℝ => Sum.elim (fun _ : Unit => w x) (fun i => w x * x i)
  refine ⟨g, ?_, ?_, ?_⟩
  · have h := hs'.sumElim (isSemialgebraicMap_id.isSemialgebraicOn hs)
    have hm := h.eval_comp (fun i : σ => X (.inl ()) * X (.inr i))
    simp only [map_mul, eval_X, Sum.elim_inl, Sum.elim_inr, id_eq] at hm
    exact hs'.sumElim hm
  · apply Continuous.continuousOn
    apply continuous_pi
    intro i
    cases i with
    | inl _ => exact hw
    | inr i => exact hw.mul (continuous_apply i)
  · intro x hx y hy
    constructor
    · intro h
      have he : w x = w y := congrFun h (.inl ())
      by_cases h0 : w x = 0
      · exact Or.inr ⟨(hz x hx).mp h0, (hz y hy).mp (he.symm.trans h0)⟩
      left
      funext i
      have hi : w x * x i = w y * y i := congrFun h (.inr i)
      rw [← he] at hi
      exact mul_left_cancel₀ h0 hi
    · rintro (rfl | ⟨ha', hb'⟩)
      · rfl
      · simp [g, (hz x hx).mpr ha', (hz y hy).mpr hb']

end KingDimcaExperiment
#print axioms KingDimcaExperiment.collapse_coordinates
