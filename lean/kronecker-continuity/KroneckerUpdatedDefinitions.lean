import KroneckerBoundaryListComparison
import KroneckerExchangeIntermediateLemma
import KroneckerBinaryFactorLemmas
import KroneckerApproachingDimensionReduction
import KroneckerFractionalPartEstimates
import KroneckerCurrentMechanicalNotation
import KroneckerBoundedMechanicalEdits
import KroneckerMechanicalEditsStatement
import KroneckerRestrictedIntegerLimits
import KroneckerCompositionMap
import KroneckerRecolCollars
import KroneckerWitnessPreparedComparison
import KroneckerManuscriptGradeRecovery
import KroneckerManuscriptExplicitNotation
import KroneckerExample25Classification
import KroneckerExample25Count
import KroneckerManuscriptBadFactors
import KroneckerManuscriptCentralNotation
import KroneckerManuscriptGradingSets
import KroneckerExplicitShellGrading
import KroneckerRecolorConstructions
import KroneckerManuscriptRunEditList
import KroneckerExchangeRecolor
import KroneckerManuscriptOuterExtension
import KroneckerManuscriptPeriodic
import KroneckerManuscriptShell
import KroneckerAmbientShadows
import KroneckerManuscriptShadowNodes
import KroneckerNaturalTightness
import KroneckerNaturalShadowNodes
import KroneckerCurrentDyckDefinitions
import KroneckerCurrentShadowDefinitions
import KroneckerEndpointDifferences
import KroneckerManuscriptRun
import KroneckerCurrentLimitStatements
import InsertionConventionCheck

/-! Lemma 2.28, Claims 1(a), 1(b) and 1(d). For a first shadow, `NEReal_shadow_nodes`
constructs the predecessor map on the realized cyclic interval. Every
positive horizontal occurrence has a first closing node, and the initial
node covers the full interval. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerPaperPathGradings
open KroneckerPaperPaths KroneckerPredecessor KroneckerPaperTraceBridge

/-- Lemma 2.28 (`lem:compatibility`, p. 24), Claims 1(b) and 1(d). Every positive horizontal occurrence in NEReal has its first
closing node, and the initial node fills the realization. -/
theorem NEReal_shadow_nodes {m : ℕ} {P : TNEPath} (g : Grading m P)
    (u v : Edge P) (hs : AmbientFirstShadow g u v) :
    let U := sample (geometricTrace (NERealGrading g u v)) (cyclicLength u v)
    ∃ p : Fin (cyclicLength u v) → Fin (cyclicLength u v),
      ValidThrough U p (cyclicLength u v) ∧ KroneckerPaperConnected.FullRoot U p ∧
      ∀ x, KroneckerPredecessor.IsHorizontal U x → 0 < (U x).grade →
        ∃ z, KroneckerPredecessor.IsNode U p x z ∧
          intervalVerticalCount U x.val (z.val+1) = intervalHorizontalGrade U x.val (z.val+1) ∧
          ∀ k, x.val < k → k ≤ z.val →
            intervalVerticalCount U x.val k < intervalHorizontalGrade U x.val k :=
  firstShadow_all_nodes g u v ((ambientFirstShadow_iff g u v).mp hs)

end KroneckerPaperPathGradings
