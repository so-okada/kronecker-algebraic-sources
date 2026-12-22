import KroneckerNaturalTightness
import KroneckerReadableMain

/-!
# The run associated with coprime dimensions

The declaration calU retains the parameter d₁. It represents the manuscript run
FrameRun(a,b) when d₁=FrameWidth(a,b). The resulting frameSlope is FrameSlope(a,b).

PDF references:
- Definition 2.29 (`def:frame`, p. 26)
- Lemma 2.30 (`lem:frame-run-positivity`, p. 26)
- Definition 2.31 (`def:frame-run`, p. 27)
- Lemma 2.33 (`lem:frame-shadow-position`, p. 31)
- Proposition 2.35 (`prop:frame`, p. 35)
-/
set_option autoImplicit false
noncomputable section
namespace KroneckerManuscriptRun
open KroneckerPaperPaths KroneckerNaturalPathGradings
open KroneckerFrameIdentity KroneckerFrameBadDensity KroneckerFrameWord
open KroneckerFramePrefix KroneckerMechanicalWords

/-- Definition 2.31. The list of vertical lengths in the frame run for the supplied frame width. -/
abbrev runLengths (a b d₁ : ℕ) : List ℕ := frameWord a b d₁

/-- The run FrameRun(a,b) of Definition 2.31 (`def:frame-run`, p. 27), specialized at d₁=FrameWidth(a,b). -/
def calU (a b d₁ : ℕ) : TNEPath := runPath (runLengths a b d₁) 0

theorem runLengths_length (a b d₁ : ℕ) : (runLengths a b d₁).length = a+1 :=
  frameWord_length a b d₁

theorem runLengths_sum (a b d₁ : ℕ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d₁) :
    (runLengths a b d₁).sum = b := frameWord_sum a b d₁ ha hb hd

theorem first_runs_vertical_count (a b d₁ : ℕ) (ha : 0 < a)
    (hb : 0 < b) (hd : 0 < d₁) :
    ((runLengths a b d₁).take a).sum = b-1 := by
  simpa [runLengths, frameWord, List.take_append, mechanicalWord_length] using
    frame_mechanical_sum a b d₁ ha hb hd

theorem connectedCount_calU (m a b d₁ d : ℕ) :
    connectedCount m (calU a b d₁) d =
      KroneckerWordCounts.runCount m (runLengths a b d₁) d := by
  rw [connectedCount_eq_pathCount]
  rfl

/-- Claim 2 of Proposition 2.35 (`prop:frame`, p. 35), for the actual Euler invariant. -/
theorem counting_colored_gradings (p : Parameters) :
    (connectedCount p.m (calU p.a p.b p.d₁) 0 : ℤ) =
      (p.m : ℤ) * KroneckerManuscriptTarget.euler
        (KroneckerScopedCanonicalPublishedEuler.family KroneckerReadableMain.geometry)
        p.m p.a p.b := by
  rw [connectedCount_calU]
  exact KroneckerScopedActualFrameApplication.literal_identity
    KroneckerReadableMain.geometry KroneckerReadableMain.counting p

end KroneckerManuscriptRun
