import KroneckerReinekePrincipalBundle
import KroneckerReinekeStableProj
import KroneckerReinekeSemistableComparison

/-! Descent from coordinate graphs to the stable image in Proj.

Compare Reineke (2008), Proposition 3.5 and §3.5. Under visibility and
separation, `principal_of_separation` gives local products over the stable
image in the analytic topology. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
namespace Reineke.King
open Reineke.Coordinates KroneckerPublishedModuli KroneckerAllMPublishedDatum
open Topology TopologicalSpace Set

variable {D : Datum} (vis : ∀ M : Matrices D, Visible M)

/-- Read the ratio graph from a point of the stable image. -/
def readback (x : stableSpace D) : target D := project ((onto vis x).choose)

theorem readback_test (x : stableSpace D) (r : Ratio D) (W : Set ℂ) :
    readback vis x ∈ test r W ↔ x ∈ stableTest r W := by
  let M := (onto vis x).choose
  have h : projection vis M = x := (onto vis x).choose_spec
  exact (eval_chart M (vis M) r W).symm.trans
    (show projection vis M ∈ stableTest r W ↔ x ∈ stableTest r W by rw [h])

theorem readback_project (M : Matrices D) : readback vis (projection vis M) = project M := by
  apply Subtype.ext
  ext ⟨r,z⟩
  have h := (readback_test vis (projection vis M) r {z}).trans (eval_chart M (vis M) r {z})
  change (∃ w ∈ ({z} : Set ℂ), (r,w) ∈ (show Image D from readback vis (projection vis M)).val) ↔
    (∃ w ∈ ({z} : Set ℂ), (r,w) ∈ graph M) at h
  simp only [Set.mem_singleton_iff,exists_eq_left] at h
  exact h

theorem continuous_readback : Continuous (readback vis) := by
  apply (continuous_generateFrom_iff (b := subbasis D)).mpr
  rintro _ ⟨r,W,hW,rfl⟩
  rw [show readback vis ⁻¹' test r W = stableTest r W from Set.ext fun x =>
    readback_test vis x r W]
  exact open_test r W hW

/-- This implication does not use acyclicity or any dimension restriction. -/
def presentation_of_coordinates (hq : IsQuotientMap (project (D := D)))
    (hf : ∀ M N : Matrices D, project M = project N ↔
      KroneckerStableOrbitEuler.orbitRel D.source D.target D.dimension D.weight M N) :
    Presentation D (stableSpace D) where
  project := projection vis
  quotient := by
    rw [isQuotientMap_iff]
    refine ⟨.of_isOpen_preimage_iff_isOpen fun U =>
      ⟨fun h => ?_,fun h => h.preimage (continuous_projection vis)⟩,onto vis⟩
    have e : U = readback vis ⁻¹' (project '' (projection vis ⁻¹' U)) := by
      ext x
      obtain ⟨M,rfl⟩ := onto vis x
      rw [Set.mem_preimage,readback_project]
      refine ⟨fun hM => ⟨M,hM,rfl⟩,?_⟩
      rintro ⟨N,hN,he⟩
      obtain ⟨g,hg⟩ := (hf N M).mp he
      have ht : KroneckerGaugeStableHomeomorphism.homeomorph
          D.source D.target D.dimension D.weight g N = M := Subtype.ext hg
      have eq := (invariant vis N g).symm.trans (congrArg (projection vis) ht)
      rw [← eq]
      exact hN
    let P : Presentation D (target D) := ⟨project,hq,hf⟩
    rw [e]
    exact (Reineke.presentation_open D P _ h).preimage (continuous_readback vis)
  fibers M N := by
    constructor
    · intro h
      apply (hf M N).mp
      rw [← readback_project vis M,← readback_project vis N,h]
    · rintro ⟨g,hg⟩
      have ht : KroneckerGaugeStableHomeomorphism.homeomorph
          D.source D.target D.dimension D.weight g M = N := Subtype.ext hg
      exact (invariant vis M g).symm.trans (congrArg (projection vis) ht)

/-- For general acyclic data the algebraic inputs are visibility of stable
points and separation from semistable points outside the orbit. -/
theorem principal_of_separation (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (H : SeparatesSemistable D) : Bundle.Principal D (projection vis) := by
  let P := semistablePresentation ha hb H
  exact Bundle.principal (presentation_of_coordinates vis P.quotient P.fibers) hz

theorem kronecker_principal_of_separation (m : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (H : SeparatesSemistable (datum m a b)) :
    Bundle.Principal (datum m a b) (projection (visible ha hb)) :=
  principal_of_separation _ (nonzero_of_source m a b ha) (acyclic m a b) (balanced m a b) H

end Reineke.King
