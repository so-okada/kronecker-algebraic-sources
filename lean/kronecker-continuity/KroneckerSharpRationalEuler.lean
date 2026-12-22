import KroneckerManuscriptRationalCounts
import KroneckerReadableMain
import KroneckerManuscriptProofDetails

/-! Lemmas 5.10 and 5.11 for the fixed Euler family. The counting identity
comes from `KroneckerReadableMain.counting` in both estimates. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerSharpRationalEuler
open KroneckerReadableMain KroneckerCurrentMechanicalNotation
open KroneckerFrameSlope KroneckerFrameBadDensity KroneckerFrameWord
open KroneckerWordCounts KroneckerPeriodicWords KroneckerRationalWordRotation

theorem upper_euler
    (D : KroneckerFrameIdentity.Parameters) (p q : ℕ)
    (hq : 1 < q) (hc : p.Coprime q)
    (hαlo : 1 < (p : ℝ) / q) (hαhi : (p : ℝ) / q < (Mrun D.m : ℝ))
    (hqa : q ≤ D.a) (hslo : 1 < frameSlope D.a D.b D.d₁)
    (hshi : frameSlope D.a D.b D.d₁ < (Mrun D.m : ℝ))
    (hclose : |frameSlope D.a D.b D.d₁ - (p : ℝ) / q| < 1 / (q : ℝ)^2) :
    ∃ K : ℕ, K ≤ (q-1)*(Dbad (frameWord D.a D.b D.d₁) (p : ℤ) q+2) ∧
      q ∣ D.a+K ∧ (D.m : ℤ) * KroneckerManuscriptTarget.euler
        (KroneckerScopedCanonicalPublishedEuler.family geometry) D.m D.a D.b ≤
        (periodicCount D.m (rationalPeriod p q)
          ((D.a+K)/q+2*⌊(p : ℝ)/(q : ℝ)⌋₊+2*⌈(K : ℝ)/(q : ℝ)⌉₊) : ℤ) := by
  exact KroneckerManuscriptRationalCounts.upper_euler geometry counting D p q
    hq hc hαlo hαhi hqa hslo hshi hclose

open KroneckerManuscriptCanonicalFrame KroneckerScopedCanonicalPublishedEuler

/-- Lemma 5.11. The canonical frame fixes
the width used for both the slope and the bad-factor count. Natural subtraction
truncates the exponent at zero. -/
theorem lower_euler (m p q a b J : ℕ) (hm : 3 ≤ m)
    (hpq : p.Coprime q) (hq : 2 ≤ q)
    (hαlo : 1 < (p : ℝ) / q) (hαhi : (p : ℝ) / q < (Mrun m : ℝ))
    (hA : KroneckerManuscriptTarget.Allowed (family geometry) m a b)
    (hab : a < b) (ha : 2 ≤ a) (_hqa : q ≤ a)
    (hslo : 1 < FrameSlope a b) (hshi : FrameSlope a b < (Mrun m : ℝ))
    (hclose : |FrameSlope a b - (p : ℝ) / q| < 1 / (q : ℝ)^2)
    (hJ : 4 ≤ J) (hsize : J*q + 5 ≤ a) :
    (periodicCount m (rationalPeriod p q) (J-3) ^
      ((a-2)/(J*q+3) - (Dbad (frameWord a b (FrameWidth a b)) (p : ℤ) q + 1)) : ℤ) ≤
      (m : ℤ) * KroneckerManuscriptTarget.euler (family geometry) m a b := by
  have hc : a.Coprime b := hA.2.2.1
  rw [frameSlope_eq_general ha hab hc] at hslo hshi hclose
  exact KroneckerManuscriptRationalCounts.lower_euler geometry counting
    (KroneckerManuscriptCanonicalFrame.parameters m a b hm ha hab hc)
    p q J hq hpq hαlo hαhi hslo hshi hclose hJ hsize

end KroneckerSharpRationalEuler
