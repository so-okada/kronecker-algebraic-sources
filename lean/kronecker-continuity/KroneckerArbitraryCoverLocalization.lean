import KroneckerUniversalCoverStableIndex
import KroneckerUniversalCoverOrbitTransport
import KroneckerSplitCoverLemmas

/-! Lemma 7.79 (`lem:cover-localization-sum`, p. 161) and Lemma 7.80 (`lem:cover-positive-euler`, p. 165) for an arbitrary universal covering of K(3).
The summands are Euler characteristics of stable orbit spaces on finite
supports. The index consists of the deck classes admitting stable
representations. Empty moduli spaces contribute zero.

In Claim 1, `KroneckerWeistDimensionClasses.push_related_iff` identifies
translation equivalence of the extended vectors with deck equivalence
on the connected cover. This includes the zero vector. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerArbitraryCoverLocalization
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerManuscriptCoverClasses KroneckerManuscriptCoverStableCoordinates
open KroneckerUniversalCoverStableIndex KroneckerUniversalCoverOrbitTransport
open KroneckerFiniteSupportDeckRepresentationTransport KroneckerUniversalCoverWordIso
open KroneckerOrdinarySingularEuler KroneckerScopedModuli KroneckerScopedWeistApplication
open KroneckerManuscriptBipartiteStability KroneckerManuscriptCoverParameters
open KroneckerUniversalWordBaseProjection KroneckerHomologyHomeomorphism
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal)

/-- Reindexing in Claim 1 of Lemma 7.79 (`lem:cover-localization-sum`, p. 161).
For positive source dimension, stable deck classes of the given universal
cover correspond bijectively to stable translation classes on the word cover. -/
def sourceIndexEquiv (a k : ℕ) (ha : 0<a) : StCovClass p a k ≃
    KroneckerWeistStableIndexEquivalence.SourceIndex a (a+k) :=
  (indexEquiv p hp a k ha).trans (KroneckerWeistStableIndexEquivalence.indexEquiv a (a+k) ha)

@[instance_reducible] def stableClassFintype (a k : ℕ) (ha : 0<a) : Fintype (StCovClass p a k) :=
  Fintype.ofEquiv (KroneckerManuscriptLocalizationIndex.Index a (a+k)) (indexEquiv p hp a k ha).symm

/-- The actual stable-orbit space on the finite support of the dimension vector. -/
def dimensionSpace (a k : ℕ) (d : DimVecFin Q) : TopCat.{0} := by
  letI := supportArrows p hp (vector d)
  exact KroneckerCanonicalSupportOrbit.space Q.toTyped (vector d)
    (negativeVertexWeight (bipartition p) a (a+k))

/-- Choose a dimension vector in the specified deck class. -/
def classSpace (a k : ℕ) (A : StCovClass p a k) : TopCat.{0} :=
  dimensionSpace p hp a k (classWitness p a k A)

/-- Lemma 7.76. A homeomorphism from the stable space of a representative to the space chosen for
its deck class. -/
def representativeHomeomorph (a k : ℕ) (ha : 0<a) (A : StCovClass p a k)
    (d : DimVecFin Q) (hclass : Quiver.DeckClass p.toHom d.val=A.val) :
    dimensionSpace p hp a k d ≃ₜ
      KroneckerWeistIndexedSpaces.space a (a+k) (sourceIndexEquiv p hp a k ha A) := by
  let q := sourceIndexEquiv p hp a k ha A
  have H := supportHomeomorph p hp (vector d) (negativeVertexWeight (bipartition p) a (a+k))
  change dimensionSpace p hp a k d ≃ₜ
    KroneckerCanonicalSupportOrbit.space coloredCoverQuiver (wordDimension p hp d)
      (fun w => negativeVertexWeight (bipartition p) a (a+k)
        (KroneckerUniversalCoverDeckTransport.vertexEquiv p hp w)) at H
  have he := congrArg (fun θ : coloredCoverQuiver.V → ℤ =>
    KroneckerCanonicalSupportOrbit.space coloredCoverQuiver (wordDimension p hp d) θ)
      (weight_pull p hp a (a+k))
  let H' := H.trans (TopCat.homeoOfIso (CategoryTheory.eqToIso he))
  have hc : Quotient.mk KroneckerWeistClassInjection.translationSetoid
      (KroneckerWeistDimensionTransport.push (wordDimension p hp d)) = q.val := by
    have hr := (class_eq_iff p hp d (classWitness p a k A)).mp
      (hclass.trans (classWitness_spec p a k A).2.2.symm)
    exact congrArg KroneckerWeistClassInjection.classMap (Quotient.sound hr)
  have hr := (KroneckerWeistIndexedSpaces.representative_spec a (a+k) q).2.2.2
  exact H'.trans ((KroneckerWeistOrbitTopology.embeddingHomeomorph (wordDimension p hp d) a (a+k)).symm.trans
    (KroneckerWeistClassTopology.classHomeomorph a (a+k) (hc.trans hr.symm)))

def classHomeomorph (a k : ℕ) (ha : 0<a) (A : StCovClass p a k) :
    classSpace p hp a k A ≃ₜ
      KroneckerWeistIndexedSpaces.space a (a+k) (sourceIndexEquiv p hp a k ha A) :=
  representativeHomeomorph p hp a k ha A (classWitness p a k A) (classWitness_spec p a k A).2.2

theorem classAdmissible (G : Geometry) (a k : ℕ) (ha : 0<a) (A : StCovClass p a k) :
    Admissible (classSpace p hp a k A) :=
  admissible_transfer (classHomeomorph p hp a k ha A)
    (coverAdmissible G a (a+k) (sourceIndexEquiv p hp a k ha A))

theorem class_euler_eq (G : Geometry) (a k : ℕ) (ha : 0<a) (A : StCovClass p a k) :
    ordinaryEuler (classSpace p hp a k A) (classAdmissible p hp G a k ha A) =
      ordinaryEuler (KroneckerWeistIndexedSpaces.space a (a+k) (sourceIndexEquiv p hp a k ha A))
        (coverAdmissible G a (a+k) (sourceIndexEquiv p hp a k ha A)) :=
  euler_eq (classHomeomorph p hp a k ha A) _ _

/-- Claim 1 of Lemma 7.79 (`lem:cover-localization-sum`, p. 161) for a given geometry and localization theorem. -/
theorem localization_sum (G : Geometry) (W : Weist G) (a k : ℕ) (ha : 0<a) :
    let := stableClassFintype p hp a k ha
    ordinaryEuler (KroneckerCanonicalKroneckerModuli.space 3 a (a+k)) (baseAdmissible G a (a+k)) =
      ∑ A : StCovClass p a k, ordinaryEuler (classSpace p hp a k A) (classAdmissible p hp G a k ha A) := by
  let := stableClassFintype p hp a k ha
  let := KroneckerSplitCoverLemmas.stableCoverFintype a k ha
  rw [KroneckerSplitCoverLemmas.localization_sum G W a k ha]
  rw [←(sourceIndexEquiv p hp a k ha).sum_comp]
  apply Finset.sum_congr rfl
  intro A _
  exact (class_euler_eq p hp G a k ha A).symm

/-- Lemma 7.80 (`lem:cover-positive-euler`, p. 165) for coprime `a, k` and a given geometry and localization theorem. -/
theorem cover_euler_ge_one (G : Geometry) (W : Weist G) (a k : ℕ) (ha : 0<a)
    (hc : a.Coprime k) (A : StCovClass p a k) :
    1 ≤ ordinaryEuler (classSpace p hp a k A) (classAdmissible p hp G a k ha A) := by
  rw [class_euler_eq p hp G a k ha A]
  exact KroneckerSplitCoverLemmas.cover_euler_ge_one G W a k hc (sourceIndexEquiv p hp a k ha A)

/-- Claim 1 of Lemma 7.79 (`lem:cover-localization-sum`, p. 161) for the canonical stable orbit spaces. -/
theorem fixed_localization_sum (a k : ℕ) (ha : 0<a) :
    letI := stableClassFintype p hp a k ha
    ordinaryEuler (KroneckerCanonicalKroneckerModuli.space 3 a (a+k))
      (baseAdmissible KroneckerReadableMain.geometry a (a+k)) =
      ∑ A : StCovClass p a k, ordinaryEuler (classSpace p hp a k A)
        (classAdmissible p hp KroneckerReadableMain.geometry a k ha A) :=
  localization_sum p hp KroneckerReadableMain.geometry KroneckerReadableMain.localization a k ha

/-- Lemma 7.80 (`lem:cover-positive-euler`, p. 165) for the canonical stable orbit spaces. -/
theorem fixed_cover_euler_ge_one (a k : ℕ) (ha : 0<a) (hc : a.Coprime k)
    (A : StCovClass p a k) :
    1 ≤ ordinaryEuler (classSpace p hp a k A)
      (classAdmissible p hp KroneckerReadableMain.geometry a k ha A) := by
    rw [class_euler_eq p hp KroneckerReadableMain.geometry a k ha A]
    exact cover_positive_of_bound KroneckerReadableMain.geometry
      (KroneckerPublishedInputBoundary.king_walter_positive KroneckerReadableMain.geometry)
      a (a+k) (Nat.coprime_self_add_right.mpr hc) (sourceIndexEquiv p hp a k ha A)

end KroneckerArbitraryCoverLocalization
