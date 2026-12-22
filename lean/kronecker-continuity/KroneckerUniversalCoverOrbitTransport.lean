import KroneckerCanonicalSupportOrbit
import KroneckerUniversalCoverWordIso
import KroneckerQuiverSupportEulerTransport
import KroneckerStableOrbitHomeomorphism
import KroneckerSupportDimensionPushforward

/-! Actual stable-orbit spaces on finite supports of an arbitrary universal cover. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerUniversalCoverOrbitTransport
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerFiniteSupportInducedQuiver KroneckerFiniteSupportDeckRepresentationTransport
open KroneckerQuiverSupportEulerTransport KroneckerUniversalCoverWordIso
open KroneckerStableOrbitEuler KroneckerColoredCoverStableUniqueness
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal) (d : Q.Vert →₀ ℕ)

local instance supportVertices {V : Type} (d : V →₀ ℕ) : Fintype (SupportVertex d) :=
  Fintype.ofFinset d.support (fun _ => Iff.rfl)

@[instance_reducible] def supportArrows : Fintype (supportQuiver Q.toTyped d).A :=
  Fintype.ofEquiv (SupportArrow coloredCoverQuiver.source coloredCoverQuiver.target
    (pullDimension (wordIso p hp) d)) (reindexSupportArrows (wordIso p hp) d)

def dimension : (supportQuiver Q.toTyped d).V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (supportDimension d)

/-- This homeomorphism reindexes matrix entries, preserves stability, and descends
through the gauge action. The source is the actual support quiver of Q. -/
def orbitHomeomorph (θ : (supportQuiver Q.toTyped d).V → ℤ) :
    letI := supportArrows p hp d
    StableOrbit (supportQuiver Q.toTyped d).source (supportQuiver Q.toTyped d).target
      (dimension d) θ ≃ₜ
    StableOrbit (supportQuiver coloredCoverQuiver (pullDimension (wordIso p hp) d)).source
      (supportQuiver coloredCoverQuiver (pullDimension (wordIso p hp) d)).target
      (supportDimension (pullDimension (wordIso p hp) d))
      (fun v => θ ((supportQuiverIso (wordIso p hp) d).vertexEquiv v)) := by
  letI := supportArrows p hp d
  exact KroneckerStableOrbitHomeomorphism.orbitHomeomorph
    (supportQuiverIso (wordIso p hp) d)
    (supportDimension (pullDimension (wordIso p hp) d)) (dimension d)
    (fun v => by simp [dimension,supportDimension,pullDimension_apply,
      supportQuiverIso,KroneckerQuiverPullbackStability.pullSupportEquiv]) θ

def supportHomeomorph (θ : Q.Vert → ℤ) :
    letI := supportArrows p hp d
    KroneckerCanonicalSupportOrbit.space Q.toTyped d θ ≃ₜ
      KroneckerCanonicalSupportOrbit.space coloredCoverQuiver (pullDimension (wordIso p hp) d)
        (fun v => θ ((wordIso p hp).vertexEquiv v)) := by
  letI := supportArrows p hp d
  exact orbitHomeomorph p hp d (KroneckerFiniteSupportStability.supportCharacter d θ)

end KroneckerUniversalCoverOrbitTransport
