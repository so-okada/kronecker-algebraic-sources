import KroneckerTreeWordEvaluation
import KroneckerManuscriptComponentCover

/-! An arbitrary universal cover of K(3) is isomorphic to the reduced-word cover. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerUniversalCoverWordIso
attribute [local instance] Classical.decEq Classical.propDecidable
open KroneckerManuscriptQuiverDefinitions
open KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerProperBipartiteQuiver KroneckerBipartiteCompleteColorFibers
open KroneckerFiniteSupportDeckRepresentationTransport
open KroneckerTreeWordEvaluation

variable {Q : Quiver} (p : Q.Covering K3)

def coloring : Coloring Q.toTyped where
  side v := if p.vertex v = true then 1 else 0
  side_lt v := by split_ifs <;> decide
  color := p.edge
  source_side a := by
    have h := p.map_source a
    change false=p.vertex (Q.source a) at h
    simp [←h]
  target_side a := by
    have h := p.map_target a
    change true=p.vertex (Q.target a) at h
    simp [←h]
  source_injective a b hc hs := by
    have h := (p.source_bijective (Q.source a)).1
      (show Quiver.sourceFiberMap p.toHom (Q.source a) ⟨a,rfl⟩ =
        Quiver.sourceFiberMap p.toHom (Q.source a) ⟨b,hs.symm⟩ from Subtype.ext hc)
    exact congrArg Subtype.val h
  target_injective a b hc hs := by
    have h := (p.target_bijective (Q.target a)).1
      (show Quiver.targetFiberMap p.toHom (Q.target a) ⟨a,rfl⟩ =
        Quiver.targetFiberMap p.toHom (Q.target a) ⟨b,hs.symm⟩ from Subtype.ext hc)
    exact congrArg Subtype.val h

theorem complete : Complete (coloring p) where
  source v hv c := by
    have hv' : p.vertex v=false := by
      change (if p.vertex v = true then 1 else 0)=0 at hv
      cases h:p.vertex v <;> simp_all
    obtain ⟨a,ha,_⟩ := p.unique_outgoing v c hv'.symm
    exact ⟨a.val,a.property,ha⟩
  target v hv c := by
    have hv' : p.vertex v=true := by
      change (if p.vertex v = true then 1 else 0)=1 at hv
      cases h:p.vertex v <;> simp_all
    obtain ⟨a,ha,_⟩ := p.unique_incoming v c hv'.symm
    exact ⟨a.val,a.property,ha⟩

def sourceVertex : Q.Vert := (p.surjective_vertices false).choose

theorem sourceVertex_over : p.vertex (sourceVertex p)=false :=
  (p.surjective_vertices false).choose_spec

theorem sourceVertex_side : (coloring p).side (sourceVertex p)=0 := by
  change (if p.vertex (sourceVertex p) = true then 1 else 0)=0
  rw [sourceVertex_over]
  simp

def wordIso (hp : p.IsUniversal) : TypedQuiverIso coloredCoverQuiver Q.toTyped :=
  evaluationIso (coloring p) (complete p) hp (sourceVertex p)
    (sourceVertex_side p)

theorem wordIso_color (hp : p.IsUniversal) (a : coloredCoverQuiver.A) :
    p.edge ((wordIso p hp).arrowEquiv a)=a.1 :=
  KroneckerUniversalWordEvaluationQuiver.evaluation_color (coloring p) (complete p) (sourceVertex p) (sourceVertex_side p) a

/-- Reindex every coordinate map and every subrepresentation along the constructed isomorphism. -/
theorem wordIso_stable_iff (hp : p.IsUniversal) (d : Q.Vert →₀ ℕ) (θ : Q.Vert → ℤ)
    (S : KroneckerFiniteQuiverHom.Representation Q.source Q.target (fun v => d v)) :
    KroneckerFiniteSupportStability.FiniteSupportStable
      (pullDimension (wordIso p hp) d) (fun v => θ ((wordIso p hp).vertexEquiv v))
      (pullRepresentation (wordIso p hp) d S) ↔
      KroneckerFiniteSupportStability.FiniteSupportStable d θ S :=
  KroneckerQuiverPullbackStability.pull_stable_iff (wordIso p hp) d θ S

end KroneckerUniversalCoverWordIso
