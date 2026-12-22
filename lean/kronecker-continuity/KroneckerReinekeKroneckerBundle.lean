import KroneckerReinekeEulerTransfer
import KroneckerReinekeFactorSeparation
import KroneckerReinekeGeneralGIT
/-! The analytic principal bundle on the independently specified GIT
target for all nonzero Kronecker dimension vectors.

The Kronecker case of the stable projection in Reineke (2008), §3.5,
is proved here in the analytic topology on the stable locus. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Reineke.Kronecker
open Reineke.Coordinates Reineke.Block KroneckerAllMPublishedDatum KroneckerPublishedModuli
open KroneckerOrdinarySingularEuler KroneckerRingQuiverFamilies Topology
variable {m a b : ℕ}

theorem axis_visible (h : a = 0 ∨ b = 0) (M : Matrices (datum m a b)) : King.Visible M := by
  let e : Out b (1*a) ≃ Fin a × Fin b :=
    Fintype.equivOfCardEq (by simp [Out,Nat.mul_comm])
  let w : Coeff m (1*a) (Fin b) := 0
  let : IsEmpty (Out b (1*a)) := Fintype.card_eq_zero_iff.mp (by
    rcases h with rfl | rfl <;> simp [Out])
  refine ⟨1,Nat.one_pos,detForm e w (by simp),?_⟩
  change value (D := datum m a b) (polynomial e w) M.val ≠ 0
  rw [value_det,Matrix.det_isEmpty]
  exact one_ne_zero

theorem visible (M : Matrices (datum m a b)) : King.Visible M := by
  by_cases ha : a = 0
  · exact axis_visible (.inl ha) M
  by_cases hb : b = 0
  · exact axis_visible (.inr hb) M
  exact King.visible (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) M

theorem separates (m a b : ℕ) : SeparatesSemistable (datum m a b) := by
  by_cases h : a = 0 ∨ b = 0
  · intro M A _ ho
    exfalso
    apply ho
    refine ⟨1,?_⟩
    rw [gauge_one]
    funext j i k
    have hi : i.val < b := i.isLt
    have hk : k.val < a := k.isLt
    omega
  push Not at h
  exact Factors.separation m (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2)

theorem nonzero (m : ℕ) (h : 0 < a+b) : Nonzero (datum m a b) := by
  intro hz
  have ha : a = 0 := congrFun hz (0 : Fin 2)
  have hb : b = 0 := congrFun hz (1 : Fin 2)
  omega

def presentation (m : ℕ) (h : 0 < a+b) :
    Presentation (datum m a b) (King.moduli (datum m a b)) :=
  King.gitPresentation (nonzero m h) (acyclic m a b) (balanced m a b) visible (separates m a b)

theorem principal (m : ℕ) (h : 0 < a+b) :
    Bundle.Principal (datum m a b) (presentation m h).project :=
  Bundle.principal _ (nonzero m h)

theorem analytic_projection (m : ℕ) (h : 0 < a+b) :
    IsOpenQuotientMap (presentation m h).project ∧
    ∀ M N, (presentation m h).project M = (presentation m h).project N ↔
      ∃ g : Gauge (datum m a b).dimension ℂ,
        gauge (datum m a b).source (datum m a b).target (datum m a b).dimension g M.val = N.val :=
  ⟨(principal m h).1,(presentation m h).fibers⟩

def comparison (m : ℕ) (h : 0 < a+b) :
    canonical (datum m a b) ≃ₜ King.moduli (datum m a b) := KroneckerPublishedModuli.Presentation.comparison (presentation m h)

theorem euler_comparison (m : ℕ) (h : 0 < a+b) :
    ∃ H : Admissible (King.moduli (datum m a b)),
      ordinaryEuler (canonical (datum m a b)) (canonical_finite _) =
        ordinaryEuler (King.moduli (datum m a b)) H :=
  euler_transfer (presentation m h) (canonical_finite _)

end Reineke.Kronecker
