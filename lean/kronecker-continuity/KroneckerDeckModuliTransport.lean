import KroneckerArbitraryCoverLocalization

/-! Deck relabeling of the actual finite-support stable-orbit spaces.
The isomorphisms of spaces here are topological. No stable representative is
chosen in the construction of the deck homeomorphism. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerDeckModuliTransport
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerManuscriptCoverClasses KroneckerManuscriptCoverStableCoordinates
open KroneckerUniversalCoverOrbitTransport KroneckerArbitraryCoverLocalization
open KroneckerFiniteSupportDeckRepresentationTransport KroneckerQuiverSupportEulerTransport
open KroneckerFiniteSupportInducedQuiver KroneckerFiniteSupportStability
open KroneckerOrdinarySingularEuler KroneckerHomologyHomeomorphism
open KroneckerManuscriptBipartiteStability KroneckerQuiverPullbackStability
open KroneckerQuiverPullbackSubrepresentations KroneckerScopedModuli KroneckerScopedWeistApplication
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal)

def orbit (d : Q.Vert →₀ ℕ) (θ : Q.Vert → ℤ) : TopCat.{0} := by
  letI := supportArrows p hp d
  exact KroneckerCanonicalSupportOrbit.space Q.toTyped d θ

/-- Definition 7.75(3). The stable orbit space for a covering dimension vector, using the internal
negative weight. -/
def moduli (a b : ℕ) (d : DimVecFin Q) :=
  orbit p hp (vector d) (negativeVertexWeight (bipartition p) a b)

theorem deck_vector (δ : Quiver.Deck p.toHom) (d : DimVecFin Q) :
    pullDimension δ.iso.symm (vector d) = vector (deckAction p δ d) := by
  ext v
  rw [pullDimension_apply]
  rfl

theorem deck_character (a b : ℕ) (δ : Quiver.Deck p.toHom) :
    (fun v => negativeVertexWeight (bipartition p) a b (δ.iso.vertexEquiv.symm v)) =
    negativeVertexWeight (bipartition p) a b := by
  funext v
  have h := (deck_preserves_parts p δ (δ.iso.vertexEquiv.symm v)).1
  rw [Equiv.apply_symm_apply] at h
  simp only [negativeVertexWeight, ← h]

theorem deck_stability (a b : ℕ) (δ : Quiver.Deck p.toHom) (d : DimVecFin Q)
    (R : KroneckerFiniteQuiverHom.Representation Q.source Q.target (fun v => vector d v)) :
    Function.Bijective (pullSubrep δ.iso.symm (vector d) R) ∧
    (FiniteSupportStable (pullDimension δ.iso.symm (vector d))
       (negativeVertexWeight (bipartition p) a b) (pullRepresentation δ.iso.symm (vector d) R) ↔
     FiniteSupportStable (vector d) (negativeVertexWeight (bipartition p) a b) R) := by
  refine ⟨⟨pullSubrep_injective _ _ _,pullSubrep_surjective _ _ _⟩,?_⟩
  have h := pull_stable_iff δ.iso.symm (vector d) (negativeVertexWeight (bipartition p) a b) R
  have he : (fun v => negativeVertexWeight (bipartition p) a b (δ.iso.symm.vertexEquiv v)) =
      negativeVertexWeight (bipartition p) a b := deck_character p a b δ
  rw [he] at h
  exact h

private def reindex (f : Q.Iso Q) (d : Q.Vert →₀ ℕ) (θ : Q.Vert → ℤ) :
    orbit p hp d θ ≃ₜ orbit p hp (pullDimension f d) (fun v => θ (f.vertexEquiv v)) := by
  letI := supportArrows p hp d
  letI := supportArrows p hp (pullDimension f d)
  exact KroneckerStableOrbitHomeomorphism.orbitHomeomorph
    (supportQuiverIso f d) (supportDimension (pullDimension f d))
    (KroneckerUniversalCoverOrbitTransport.dimension (Q := Q) d)
    (fun v => (pullDimension_apply f d v.val).symm)
    (supportCharacter d θ)

/-- Lemma 7.76, Claim 1 on complex points. Relabel by the given deck map. -/
def deckHomeomorph (a b : ℕ) (δ : Quiver.Deck p.toHom) (d : DimVecFin Q) :
    moduli p hp a b d ≃ₜ moduli p hp a b (deckAction p δ d) := by
  have h := reindex p hp δ.iso.symm (vector d) (negativeVertexWeight (bipartition p) a b)
  have he : (fun v => negativeVertexWeight (bipartition p) a b (δ.iso.symm.vertexEquiv v)) =
      negativeVertexWeight (bipartition p) a b := deck_character p a b δ
  rw [deck_vector p δ d, he] at h
  exact h

/-- Lemma 7.76 (`lem:cover-moduli-deck-invariance`, p. 159).
Deck transformations preserve nonemptiness of the stable moduli space. -/
theorem deck_nonempty (a b : ℕ) (δ : Quiver.Deck p.toHom) (d : DimVecFin Q) :
    Nonempty (moduli p hp a b d) ↔ Nonempty (moduli p hp a b (deckAction p δ d)) :=
  (deckHomeomorph p hp a b δ d).toEquiv.nonempty_congr

theorem deck_euler (a b : ℕ) (δ : Quiver.Deck p.toHom) (d : DimVecFin Q)
    (h : Admissible (moduli p hp a b d)) :
    ordinaryEuler (moduli p hp a b d) h =
    ordinaryEuler (moduli p hp a b (deckAction p δ d))
      (admissible_transfer (deckHomeomorph p hp a b δ d).symm h) :=
  euler_eq (deckHomeomorph p hp a b δ d) _ _

/-- Lemma 7.80 with the given dimension vector on both sides of the implication. -/
theorem dimension_euler_ge_one (G : Geometry) (W : Weist G) (a k : ℕ) (ha : 0 < a) (hc : a.Coprime k)
    (d : DimVecFin Q) (hd : d ∈ KroneckerManuscriptCoverClasses.CovDim p a (a+k))
    (hn : Nonempty (dimensionSpace p hp a k d)) :
    ∃ h : Admissible (dimensionSpace p hp a k d),
      1 ≤ ordinaryEuler (dimensionSpace p hp a k d) h := by
  let _ := supportArrows p hp (vector d)
  have hs := (hasStable_iff p a (a+k) ha d hd).mpr
    ((KroneckerCanonicalSupportOrbit.nonempty_iff Q.toTyped (vector d)
      (negativeVertexWeight (bipartition p) a (a+k))).mp hn)
  let A : StCovClass p a k := ⟨Quiver.DeckClass p.toHom d.val, d, hd, hs, rfl⟩
  let e := (representativeHomeomorph p hp a k ha A d rfl).trans
    (classHomeomorph p hp a k ha A).symm
  have h := classAdmissible p hp G a k ha A
  refine ⟨admissible_transfer e h, ?_⟩
  rw [euler_eq e _ h]
  exact cover_euler_ge_one p hp G W a k ha hc A
end KroneckerDeckModuliTransport
