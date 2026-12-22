import KroneckerManuscriptTreeReduced
import KroneckerUniversalWordEvaluationQuiver
import KroneckerBoundedWordEulerRealization

/-! Reduced-word evaluation is bijective on any complete properly colored tree. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerTreeWordEvaluation
open KroneckerManuscriptQuiverDefinitions KroneckerAbelianCover
open KroneckerProperBipartiteQuiver KroneckerBipartiteCompleteColorFibers
open KroneckerReducedColorWords KroneckerColorMoveWordEvaluation
open KroneckerBipartiteColorMoves KroneckerUniversalWordEvaluationQuiver
open KroneckerFiniteSupportDeckRepresentationTransport KroneckerWordParity

variable {Q : Quiver} (C : Coloring Q.toTyped) (H : Complete C)

theorem eval_injective (hQ : Q.underlyingGraph.IsTree) (u : Q.Vert) :
    Function.Injective (eval C H u) := by
  intro w z he
  apply KroneckerBoundedWordEvaluationInjectivity.words_eq_below_girth C H
    (w.val.length+z.val.length+1) _ u w z he (by omega)
  intro v p hp hne
  rw [KroneckerManuscriptTreeReduced.reducedForest hQ v p hp] at hne
  exact False.elim (Nat.lt_irrefl 0 hne)

theorem reached_adjacent (hs : Q.underlyingGraph.IsSimple) (u : Q.Vert)
    {v w : Q.Vert} (h : (Q.underlyingGraph.simpleGraph hs).Adj v w)
    (hw : w ∈ Set.range (eval C H u)) : v ∈ Set.range (eval C H u) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨z,rfl⟩ := hw
  refine ⟨toggle (C.color a) z,?_⟩
  rw [eval_toggle]
  change s(Q.source a,Q.target a)=s(v,eval C H u z) at ha
  rcases Sym2.eq_iff.mp ha with h|h
  · rw [←h.2,move_target]; exact h.1
  · rw [←h.1,move_source]; exact h.2

theorem eval_surjective (hQ : Q.underlyingGraph.IsTree) (u : Q.Vert) :
    Function.Surjective (eval C H u) := by
  obtain ⟨hs,ht⟩ := hQ
  have walk_closed : ∀ {v w}, (Q.underlyingGraph.simpleGraph hs).Walk v w →
      w ∈ Set.range (eval C H u) → v ∈ Set.range (eval C H u) := by
    intro v w p
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hw => reached_adjacent C H hs u h (ih hw)
  intro v
  obtain ⟨p⟩ := ht.1 v u
  exact walk_closed p ⟨root,rfl⟩

theorem evaluation_arrow_bijective (hQ : Q.underlyingGraph.IsTree)
    (u : Q.Vert) (hu : C.side u=0) :
    Function.Bijective (evaluationMap C H u hu).arrow := by
  constructor
  · intro a b he
    have hc := congrArg C.color he
    rw [evaluation_color,evaluation_color] at hc
    have hs := congrArg Q.toTyped.source he
    rw [(evaluationMap C H u hu).source,(evaluationMap C H u hu).source] at hs
    exact Prod.ext hc (Subtype.ext (eval_injective C H hQ u hs))
  · intro a
    obtain ⟨w,hw⟩ := eval_surjective C H hQ u (Q.source a)
    have hw0 : parity w=0 := by
      rw [←evaluation_side C H u hu,hw,C.source_side]
    refine ⟨(C.color a,⟨w,hw0⟩),?_⟩
    apply C.source_injective
    · exact evaluation_color C H u hu _
    · exact ((evaluationMap C H u hu).source _).trans hw

def evaluationIso (hQ : Q.underlyingGraph.IsTree) (u : Q.Vert) (hu : C.side u=0) :
    TypedQuiverIso coloredCoverQuiver Q.toTyped where
  vertexEquiv := Equiv.ofBijective (eval C H u) ⟨eval_injective C H hQ u,eval_surjective C H hQ u⟩
  arrowEquiv := Equiv.ofBijective (evaluationMap C H u hu).arrow (evaluation_arrow_bijective C H hQ u hu)
  map_source := (evaluationMap C H u hu).source
  map_target := (evaluationMap C H u hu).target

end KroneckerTreeWordEvaluation
