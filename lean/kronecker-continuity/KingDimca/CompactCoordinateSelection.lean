import SemialgebraicMinimizers
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Coordinate selection on compact sets

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set
variable {σ : Type}

def coordinateMinimum (S : Set (σ → ℝ)) (i : σ) : Set (σ → ℝ) :=
  {x | x ∈ S ∧ ∀ y ∈ S, x i ≤ y i}

theorem coordinateMinimum_compact (S : Set (σ → ℝ)) (i : σ) (hS : IsCompact S) :
    IsCompact (coordinateMinimum S i) := by
  have hclosed : IsClosed {x : σ → ℝ | ∀ y ∈ S, x i ≤ y i} := by
    have h := isClosed_iInter fun y : σ → ℝ =>
      isClosed_iInter fun _ : y ∈ S => isClosed_le (show Continuous (fun x : σ → ℝ => x i) from continuous_apply i)
        (show Continuous (fun _ : σ → ℝ => y i) from continuous_const)
    simpa only [ofPred_forall] using h
  exact hS.inter_right hclosed

theorem coordinateMinimum_nonempty (S : Set (σ → ℝ)) (i : σ)
    (hS : IsCompact S) (hne : S.Nonempty) : (coordinateMinimum S i).Nonempty := by
  obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hne (continuous_apply i).continuousOn
  exact ⟨x, hx, hmin⟩

def coordinateSelection (S : Set (σ → ℝ)) : List σ → Set (σ → ℝ)
  | [] => S
  | i :: l => coordinateSelection (coordinateMinimum S i) l

theorem coordinateSelection_subset (l : List σ) (S : Set (σ → ℝ)) :
    coordinateSelection S l ⊆ S := by
  induction l generalizing S with
  | nil => exact subset_rfl
  | cons i l ih => exact (ih _).trans (fun _ h => h.1)

theorem coordinateSelection_compact_nonempty (l : List σ) (S : Set (σ → ℝ))
    (hS : IsCompact S) (hne : S.Nonempty) :
    IsCompact (coordinateSelection S l) ∧ (coordinateSelection S l).Nonempty := by
  induction l generalizing S with
  | nil => exact ⟨hS, hne⟩
  | cons i l ih =>
    exact ih _ (coordinateMinimum_compact S i hS) (coordinateMinimum_nonempty S i hS hne)

theorem coordinateSelection_agree (l : List σ) (S : Set (σ → ℝ))
    {x y : σ → ℝ} (hx : x ∈ coordinateSelection S l) (hy : y ∈ coordinateSelection S l) :
    ∀ i ∈ l, x i = y i := by
  induction l generalizing S with
  | nil => simp
  | cons j l ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · have hx' := coordinateSelection_subset l (coordinateMinimum S i) hx
      have hy' := coordinateSelection_subset l (coordinateMinimum S i) hy
      exact le_antisymm (hx'.2 y hy'.1) (hy'.2 x hx'.1)
    · exact ih _ hx hy i hi

theorem coordinateSelection_unique (l : List σ) (hall : ∀ i : σ, i ∈ l)
    (S : Set (σ → ℝ)) (hS : IsCompact S) (hne : S.Nonempty) :
    ∃! x, x ∈ coordinateSelection S l := by
  obtain ⟨x, hx⟩ := (coordinateSelection_compact_nonempty l S hS hne).2
  refine ⟨x, hx, ?_⟩
  intro y hy
  funext i
  exact coordinateSelection_agree l S hy hx i (hall i)

def coordinateSelectionRelation (R : Set (σ ⊕ σ → ℝ)) : List σ → Set (σ ⊕ σ → ℝ)
  | [] => R
  | i :: l => coordinateSelectionRelation (polynomialMinimizers R (MvPolynomial.X i)) l

theorem coordinateSelectionRelation_fiber (l : List σ) (R : Set (σ ⊕ σ → ℝ))
    (x : σ → ℝ) :
    {y | Sum.elim x y ∈ coordinateSelectionRelation R l} =
      coordinateSelection {y | Sum.elim x y ∈ R} l := by
  induction l generalizing R with
  | nil => rfl
  | cons i l ih =>
    rw [coordinateSelectionRelation, ih, coordinateSelection]
    congr 1
    ext y
    simp [polynomialMinimizers, coordinateMinimum, Function.comp_def]

theorem coordinateSelectionRelation_isSemialgebraic [Finite σ]
    (l : List σ) {R : Set (σ ⊕ σ → ℝ)} (hR : TauCeti.IsSemialgebraic R) :
    TauCeti.IsSemialgebraic (coordinateSelectionRelation R l) := by
  induction l generalizing R with
  | nil => exact hR
  | cons i l ih => exact ih (polynomialMinimizers_isSemialgebraic hR (MvPolynomial.X i))

theorem coordinateSelectionRelation_unique (l : List σ) (hall : ∀ i : σ, i ∈ l)
    (R : Set (σ ⊕ σ → ℝ)) (x : σ → ℝ)
    (hc : IsCompact {y | Sum.elim x y ∈ R}) (hne : ∃ y, Sum.elim x y ∈ R) :
    ∃! y, Sum.elim x y ∈ coordinateSelectionRelation R l := by
  change ∃! y, y ∈ {y | Sum.elim x y ∈ coordinateSelectionRelation R l}
  rw [coordinateSelectionRelation_fiber]
  exact coordinateSelection_unique l hall _ hc hne
end KingDimcaExperiment
#print axioms KingDimcaExperiment.coordinateMinimum_compact
#print axioms KingDimcaExperiment.coordinateSelection_compact_nonempty
#print axioms KingDimcaExperiment.coordinateSelection_unique

#print axioms KingDimcaExperiment.coordinateSelectionRelation_fiber
#print axioms KingDimcaExperiment.coordinateSelectionRelation_isSemialgebraic
#print axioms KingDimcaExperiment.coordinateSelectionRelation_unique
