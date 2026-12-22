import RealSemialgebraic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import Mathlib.Topology.Order.Compact

/-! Polynomial minimizers in semialgebraic relations. Compact-fiber existence
is explicit; this does not assert compactness of stable orbits or continuity
of a selection of representatives. -/
noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set
variable {σ : Type} [Finite σ]

def polynomialMinimizers (R : Set (σ ⊕ σ → ℝ)) (P : MvPolynomial σ ℝ) :
    Set (σ ⊕ σ → ℝ) :=
  {w | w ∈ R ∧ ∀ z : σ → ℝ, Sum.elim (w ∘ Sum.inl) z ∈ R →
    MvPolynomial.eval (w ∘ Sum.inr) P ≤ MvPolynomial.eval z P}

theorem polynomialMinimizers_isSemialgebraic
    {R : Set (σ ⊕ σ → ℝ)} (hR : TauCeti.IsSemialgebraic R) (P : MvPolynomial σ ℝ) :
    TauCeti.IsSemialgebraic (polynomialMinimizers R P) := by
  let f : σ ⊕ σ → (σ ⊕ σ) ⊕ σ := Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  have hc := TauCeti.isSemialgebraic_eval_nonneg (σ := (σ ⊕ σ) ⊕ σ)
    (MvPolynomial.rename Sum.inr P - MvPolynomial.rename (Sum.inl ∘ Sum.inr) P)
  have h := ((hR.preimage_comp f).compl.union hc).setOf_forall_sumElim
  convert hR.inter h using 1
  ext w
  have heq (z : σ → ℝ) : (fun i => Sum.elim w z (f i)) =
      Sum.elim (fun i => w (Sum.inl i)) z := by
    funext i
    cases i <;> rfl
  simp [polynomialMinimizers, heq, MvPolynomial.eval_rename, Function.comp_def,
    sub_nonneg, or_iff_not_imp_left]

omit [Finite σ] in
theorem polynomialMinimizers_nonempty_fiber
    (R : Set (σ ⊕ σ → ℝ)) (P : MvPolynomial σ ℝ) (x : σ → ℝ)
    (hc : IsCompact {y : σ → ℝ | Sum.elim x y ∈ R})
    (hne : ∃ y : σ → ℝ, Sum.elim x y ∈ R)
    (hP : Continuous (fun y : σ → ℝ => MvPolynomial.eval y P)) :
    ∃ y : σ → ℝ, Sum.elim x y ∈ polynomialMinimizers R P := by
  obtain ⟨y, hy, hmin⟩ := hc.exists_isMinOn hne hP.continuousOn
  exact ⟨y, hy, hmin⟩
end KingDimcaExperiment
#print axioms KingDimcaExperiment.polynomialMinimizers_isSemialgebraic
#print axioms KingDimcaExperiment.polynomialMinimizers_nonempty_fiber
