import KroneckerManuscriptProofDetails
import KroneckerExample25Count
import KroneckerComponentCorrespondence
import KroneckerManuscriptComponentCover
import KroneckerManuscriptArrowOperators

/-!
# Frame bounds, prefix counts and the bipartition of a glued quiver

Manuscript references include Lemma 2.30, Example 2.36, Definition 7.6, Definition 7.12, Definition 7.13, Definition 7.19, Definition 7.28, Definition 7.35, Definition 7.36, Example 9.16.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerManuscriptCanonicalFrame
open KroneckerPaperPaths

/-- Lemma 2.30 (`lem:frame-run-positivity`, p. 26), Claim 1. -/
theorem frameSlope_lower {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : a.Coprime b) :
    1 + 1 / ((a:ℝ)+1) ≤ FrameSlope a b := by
  have hap : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hw : (a:ℝ)+1 ≤ FrameWidth a b := by
    exact_mod_cast (show a+1 ≤ FrameWidth a b from (dimensions ha hab hc).1)
  rw [frameSlope_formula ha hab hc]
  calc
    _ = ((a:ℝ)+1)/a - 1/((a:ℝ)*((a:ℝ)+1)) := by field_simp; ring
    _ ≤ _ := sub_le_sub (div_le_div_of_nonneg_right
      (by exact_mod_cast (show a+1 ≤ b from hab)) hap.le)
      (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hw hap.le))

theorem frame_2_5 :
    FrameWidth 2 5 = 3 ∧ FrameHeight 2 5 = 7 ∧ FrameRun 2 5 = runPath [2,2,1] 0 := by
  have hw : FrameWidth 2 5 = 3 := by
    unfold FrameWidth
    rw [← inverseResidue_unique (a:=2) (b:=5) (t:=1) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  refine ⟨hw, ?_, ?_⟩
  · unfold FrameHeight
    rw [hw]
  · unfold FrameRun
    rw [hw]
    exact congrArg (fun l => runPath l 0) KroneckerExample25.frame_word
end KroneckerManuscriptCanonicalFrame

namespace KroneckerManuscriptQuiverDefinitions

theorem exchange_prefix_values :
    let z := fun i => [2,1,1,2].getD i 0
    let z₁ := fun i => [1,2,1,2].getD i 0
    let y := fun i => [1,2,2,1].getD i 0
    [PrefDiff z y 1, PrefDiff z y 2, PrefDiff z y 3, PrefDiff z y 4] = [1,0,-1,0] ∧
    PrefDiffAbsSum z y 4 = 2 ∧ PrefDiffAbsSum z₁ y 4 = 1 ∧ PrefDiffAbsSum y y 4 = 0 := by
  decide

theorem Quiver.isComponent_iff_maximal (Q : Quiver) (U : Set Q.Vert) :
    Q.IsComponent U ↔ Q.underlyingGraph.MaximalConnectedVertices U :=
  (Graph.maximal_iff_component Q.underlyingGraph U).symm

/-- Definition 7.13. Bipartite quivers. -/
def Quiver.SimpleBipartite (Q : Quiver) := Q.IsBipartite ∧ Q.underlyingGraph.IsSimple
/-- Definition 7.36. Flow sum equations. -/
def Graph.PositiveFlow (G : Graph) (f : G.Flow) := ∀ e, 0 < f e
/-- Definition 7.6. Edge colorings. -/
structure ColoredGraph.ColorIso {C : Type} (G H : ColoredGraph C) where
  graphIso : G.1.Iso H.1
  preserves_color : ∀ e, H.2 (graphIso.edgeEquiv e) = G.2 e
/-- Definition 7.28. Isomorphisms and markings of colored representations. -/
def MarkedObject.Distinct {C : Type} {k : ℕ} (R : MarkedObject C k) :=
  Function.Injective R.marking

namespace Representation
variable {Q : Quiver}
/-- Definition 7.19(6) (`def:quiver-representations`, p. 105). The isomorphism class of R on the
fixed quiver Q, with the identity on Q. -/
def isomClass (R : Representation Q) : Set (Representation Q) :=
  {S | Nonempty (R.Iso S (Quiver.Iso.refl Q))}
/-- Definition 7.19. Representations of quivers. -/
def SubRep.IsZero {R : Representation Q} (W : R.SubRep) := ∀ v, W.space v = ⊥
/-- Definition 7.19. Representations of quivers. -/
def SubRep.IsProper {R : Representation Q} (W : R.SubRep) := ∃ v, W.space v ≠ ⊤
end Representation

/-- Definition 7.35(1). The partition into sources and sinks of the glued quiver. -/
def GlueData.gluedBipartition {C : Type} (D : GlueData C) : D.quiver.1.Bipartition where
  sources := {v | match v with
    | .inl _ => True
    | .inr p => p.2 ∈ (D.bipartition p.1).sources}
  sinks := {v | match v with
    | .inl _ => False
    | .inr p => p.2 ∈ (D.bipartition p.1).sinks}
  disjoint := by
    apply Set.disjoint_left.mpr
    rintro (i|⟨b,v⟩) h k
    · exact k
    · exact Set.disjoint_left.mp (D.bipartition b).disjoint (show v ∈ (D.bipartition b).sources from h) k
  exhaustive := by
    apply Set.eq_univ_of_forall
    rintro (i|⟨b,v⟩)
    · exact Or.inl trivial
    · have hv : v ∈ (D.bipartition b).sources ∪ (D.bipartition b).sinks := by
        rw [(D.bipartition b).exhaustive]
        trivial
      exact hv
  source_mem := by
    rintro (⟨b,e⟩|e)
    · exact (D.bipartition b).source_mem e
    · trivial
  target_mem := by
    rintro (⟨b,e⟩|e)
    · exact (D.bipartition b).target_mem e
    · exact (D.vacant e).1
end KroneckerManuscriptQuiverDefinitions
