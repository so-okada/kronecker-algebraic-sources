import KroneckerManuscriptWalkConnectivity
import KroneckerConnectedCoverFiniteness

/-! Lemma 7.77 (`lem:cover-trees-finite`, p. 159) and Lemma 7.78 (`lem:cover-stability`, p. 160) for the actual specified covering. The finite class
set includes every connected support, not only supports admitting stability. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerArbitraryCoverConnectedClasses
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerManuscriptCoverClasses KroneckerManuscriptCoverStableCoordinates
open KroneckerUniversalCoverStableIndex KroneckerUniversalCoverWordIso
open KroneckerFiniteSupportInducedQuiver KroneckerFiniteSupportDeckRepresentationTransport
open KroneckerFiniteSupportStability KroneckerManuscriptWalkConnectivity
open KroneckerQuiverSupportEulerTransport KroneckerTypedQuiverMaps
open KroneckerAbelianCover KroneckerReducedColorWords KroneckerDeckDimensionClasses
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : Quiver}

theorem transport_walks {P R : TypedQuiver} (f : TypedQuiverIso P R)
    (hc : ∀ u v, Nonempty (LabeledWalk P.source P.target u v)) :
    ∀ u v, Nonempty (LabeledWalk R.source R.target u v) := by
  intro u v
  obtain ⟨w⟩ := hc (f.vertexEquiv.symm u) (f.vertexEquiv.symm v)
  have h := (isoMap f).walk w
  simpa only [isoMap,Equiv.apply_symm_apply] using Nonempty.intro h

/-- Stability of the given representation implies connectedness of its full
induced support. No universal-cover hypothesis is needed for this implication. -/
theorem stable_support_connected (p : Q.Covering K3) (a b : ℕ) (ha : 0<a)
    (d : DimVecFin Q) (hd : d ∈ CovDim p a b)
    (R : Representation Q) (hDim : R.dimension=d.val) (hR : R.support.Finite)
    (hstable : KroneckerManuscriptBipartiteStability.Stable (bipartition p) R hR) :
    (Q.fullSubquiver (VecSupp d.val)).Connected := by
  obtain ⟨S,hS⟩ := (hasStable_iff p a b ha d hd).mp ⟨R,hDim,hR,hstable⟩
  let : Fintype (supportQuiver Q.toTyped (vector d)).V :=
    Fintype.ofFinset (vector d).support (by intro v; rfl)
  apply (support_connected_iff d).mpr
  exact KroneckerStableSupportTypedConnectivity.finite_stable_walk_connected
    (supportQuiver Q.toTyped (vector d)) (supportDimension (vector d))
    (restrictToSupport Q.toTyped (vector d) S)
    (KroneckerFiniteSupportStability.supportCharacter (vector d)
      (KroneckerManuscriptBipartiteStability.negativeVertexWeight (bipartition p) a b))
    ((finiteSupportStable_iff_restrict Q.toTyped (vector d) _ S).mp hS)
    (fun v => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp v.property))

/-- The canonical support graph is connected whenever its typed walks connect. -/
theorem word_support_preconnected (d : Word →₀ ℕ)
    (hc : ∀ u v, Nonempty (LabeledWalk (supportQuiver coloredCoverQuiver d).source
      (supportQuiver coloredCoverQuiver d).target u v)) :
    (KroneckerCoverSupportRadius.supportGraph d).Preconnected := by
  intro u v
  obtain ⟨w⟩ := hc u v
  induction w with
  | nil => exact ⟨.nil⟩
  | forward a w ih =>
    obtain ⟨t⟩ := ih
    exact ⟨SimpleGraph.Walk.cons ⟨a.val.1,rfl⟩ t⟩
  | backward a w ih =>
    obtain ⟨t⟩ := ih
    have ha : (KroneckerCoverSupportRadius.supportGraph d).Adj
        ((supportQuiver coloredCoverQuiver d).source a)
        ((supportQuiver coloredCoverQuiver d).target a) := ⟨a.val.1,rfl⟩
    exact ⟨SimpleGraph.Walk.cons ha.symm t⟩

variable (p : Q.Covering K3) (hp : p.IsUniversal)

theorem word_support_connected (d : DimVecFin Q)
    (hd : (Q.fullSubquiver (VecSupp d.val)).Connected) :
    (KroneckerCoverSupportRadius.supportGraph (wordDimension p hp d)).Preconnected := by
  apply word_support_preconnected
  exact transport_walks (supportQuiverIso (wordIso p hp) (vector d)).symm
    ((support_connected_iff d).mp hd)

def classMap : DimensionClass → Set (Q.Vert → ℕ) :=
  Quotient.lift (fun d => Quiver.DeckClass p.toHom ((wordDimensionEquiv p hp).symm d).val)
    (by
      intro d e h
      apply (KroneckerUniversalCoverStableIndex.class_eq_iff p hp _ _).mpr
      change dimensionSetoid.r
        (wordDimensionEquiv p hp ((wordDimensionEquiv p hp).symm d))
        (wordDimensionEquiv p hp ((wordDimensionEquiv p hp).symm e))
      simpa only [Equiv.apply_symm_apply] using h)

theorem classMap_word (d : DimVecFin Q) :
    classMap p hp (Quotient.mk dimensionSetoid (wordDimension p hp d))=
      Quiver.DeckClass p.toHom d.val := by
  change Quiver.DeckClass p.toHom
    ((wordDimensionEquiv p hp).symm (wordDimensionEquiv p hp d)).val=_
  rw [Equiv.symm_apply_apply]

include hp in
/-- Lemma 7.77 (`lem:cover-trees-finite`, p. 159) with the printed set of all connected support classes. -/
theorem connected_classes_finite (a b : ℕ) (ha : 0<a) :
    Set.Finite {A : Set (Q.Vert → ℕ) | ∃ d ∈ CovDim p a b,
      (Q.fullSubquiver (VecSupp d.val)).Connected ∧ Quiver.DeckClass p.toHom d.val=A} := by
  have hf := (KroneckerConnectedCoverFiniteness.connected_classes_finite (a+b)).image (classMap p hp)
  apply hf.subset
  rintro A ⟨d,hd,hc,rfl⟩
  have hcompat := (compatible_iff p hp d a b).mpr hd
  refine ⟨Quotient.mk dimensionSetoid (wordDimension p hp d),?_,classMap_word p hp d⟩
  refine ⟨wordDimension p hp d,rfl,?_,word_support_connected p hp d hc,?_⟩
  · exact Finsupp.support_nonempty_iff.mpr
      (KroneckerManuscriptCoverParameters.compatible_nonzero _ a b ha hcompat)
  · exact KroneckerManuscriptCoverParameters.compatible_total _ a b hcompat

end KroneckerArbitraryCoverConnectedClasses
