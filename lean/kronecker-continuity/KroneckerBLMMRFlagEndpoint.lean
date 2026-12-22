import KroneckerBLMMRFlagSlope
import KroneckerBLMMRFlagBound

/-!
# Stability at the positive end of the path

The determinant of the central subrepresentation dominates all flag
terms at an explicit finite threshold. This is the stability comparison
in Section 6 of the flag proof notes linked from ../BLMMR-PRIMITIVE.md. It concerns subspaces, without any assertion
about a topology on the orbit set or the Euler number of a bundle.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module
open scoped BigOperators
variable {m a b : ℕ} {S : Finset Label}

private theorem sum_two (f : Bool → ℤ) : ∑ t, f t = f false + f true := by
  have h : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [h, Finset.sum_insert (by decide : false ∉ ({true} : Finset Bool)),
    Finset.sum_singleton]

/-- A centered weight is obtained by clearing the total dimension
from the average. This scales all flag coefficients by the same factor. -/
def Parameter.center (θ : Parameter) (S : Finset Label) : Parameter where
  steps := θ.steps
  terminal t := (size false S + size true S : ℤ) * θ.terminal t - θ.wt (⊤ : Spaces S)
  coeff i := (size false S + size true S : ℤ) * θ.coeff i
  nonneg i hi := mul_nonneg (by positivity) (θ.nonneg i hi)

theorem Parameter.wt_center (θ : Parameter) (U : Spaces S) :
    (θ.center S).wt U =
      (size false S + size true S : ℤ) * θ.wt U -
        θ.wt (⊤ : Spaces S) * ((finrank ℂ (U false) : ℤ) + finrank ℂ (U true)) := by
  let n : ℤ := (size false S : ℤ) + size true S
  have hs : (∑ i ∈ θ.steps, n * θ.coeff i *
        (finrank ℂ (U i.1 ⊓ stepSpace S i.1 i.2 : Submodule ℂ (Fibre S i.1)) : ℤ)) =
      n * ∑ i ∈ θ.steps, θ.coeff i *
        (finrank ℂ (U i.1 ⊓ stepSpace S i.1 i.2 : Submodule ℂ (Fibre S i.1)) : ℤ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_assoc _ _ _
  rw [Parameter.wt, Parameter.wt, sum_two, sum_two]
  dsimp only [Parameter.center]
  dsimp only [n] at hs
  rw [hs]
  ring

theorem Parameter.center_zero (θ : Parameter) (S : Finset Label) :
    (θ.center S).wt (⊤ : Spaces S) = 0 := by
  rw [Parameter.wt_center]
  simp [Fibre, size, mul_comm]

/-- Add N times the central stability weight. -/
def Parameter.tilt (θ : Parameter) (a b : ℕ) (N : ℤ) : Parameter where
  steps := θ.steps
  terminal t := θ.terminal t + N * (if t then (a : ℤ) else -(b : ℤ))
  coeff := θ.coeff
  nonneg := θ.nonneg

theorem Parameter.wt_tilt (θ : Parameter) (a b : ℕ) (N : ℤ) (U : Spaces S) :
    (θ.tilt a b N).wt U = θ.wt U + N * slopeNumerator a b U := by
  simp only [Parameter.wt, sum_two, Parameter.tilt, slopeNumerator,
    Bool.false_eq_true, ite_false, ite_true]
  ring

def CentralStable (A : Blocks m S S) : Prop :=
  ∀ U : Spaces S, Invariant A U → U ≠ ⊥ → U ≠ ⊤ →
    slopeNumerator (size false S) (size true S) U < 0

private theorem tilted_sign (w d N : ℤ) (hw : |w| < N) (hd : d ≠ 0) :
    w + N * d < 0 ↔ d < 0 := by
  have hN : 0 ≤ N := (abs_nonneg w).trans hw.le
  obtain ⟨hl, hr⟩ := abs_lt.mp hw
  constructor
  · intro h
    by_contra hn
    have hh := mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) hN
    rw [mul_one] at hh
    omega
  · intro h
    have hh := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) hN
    rw [mul_neg_one] at hh
    omega

/-- For every central matrix tuple the same bound works, independently
of the entries and of the bases used to put the flags in coordinate form. -/
theorem stable_at_endpoint (θ : Parameter) (A : Blocks m S S)
    (ha : size false S = a) (hb : size true S = b)
    (hc : a.Coprime b) (N : ℤ) (hN : (θ.center S).bound S < N) :
    ((θ.center S).tilt a b N).Stable A ↔ CentralStable A := by
  have htop : slopeNumerator a b (⊤ : Spaces S) = 0 := by
    rw [← ha, ← hb]
    simp [slopeNumerator, Fibre, size, mul_comm]
  have hsg (U : Spaces S) (hn : U ≠ ⊥) (hp : U ≠ ⊤) :
      ((θ.center S).tilt a b N).wt U < 0 ↔ slopeNumerator a b U < 0 := by
    rw [Parameter.wt_tilt]
    exact tilted_sign _ _ _ (lt_of_le_of_lt ((θ.center S).wt_bound U) hN)
      (slope_ne_zero ha hb hc U hn hp)
  unfold CentralStable
  rw [ha, hb]
  constructor
  · intro h U hi hn hp
    exact (hsg U hn hp).mp (h.2 U hi hn hp)
  · intro h
    refine ⟨?_, fun U hi hn hp => (hsg U hn hp).mpr (h U hi hn hp)⟩
    rw [Parameter.wt_tilt, θ.center_zero S, htop, mul_zero, add_zero]

end BLMMRPrimitive.Flags
end
