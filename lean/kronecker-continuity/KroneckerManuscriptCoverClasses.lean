import KroneckerManuscriptComponentCover
import KroneckerManuscriptBipartiteStability

/-!
# Dimension classes on a specified covering

The covering p determines the source and sink parts, the stability weight, and the deck
action. Stable classes are defined by existence of a stable finite-support complex
representation. This module does not construct a moduli scheme for an arbitrary covering.

PDF references:
- Definition 7.71 (`def:covering-arrow-coloring`, p. 154)
- Definition 7.75 (`def:cover-dimension-classes`, p. 158)
-/

noncomputable section
set_option autoImplicit false

namespace KroneckerManuscriptCoverClasses
open KroneckerManuscriptQuiverDefinitions
open KroneckerManuscriptQuiverDefinitions.WordQuiver

variable {Q : Quiver}

/-! ## Source and sink dimensions for the specified covering -/

/-- Definition 7.71(1). Pull back the source false and sink true of K3 along p.vertex. -/
def bipartition (p : Q.Covering K3) : Q.Bipartition where
  sources := {v | p.vertex v = false}
  sinks := {v | p.vertex v = true}
  disjoint := Set.disjoint_left.mpr (fun _ hf ht => Bool.noConfusion (hf.symm.trans ht))
  exhaustive := by
    ext v
    change (p.vertex v = false ∨ p.vertex v = true) ↔ True
    cases p.vertex v
    · exact ⟨fun _ => trivial,fun _ => Or.inl rfl⟩
    · exact ⟨fun _ => trivial,fun _ => Or.inr rfl⟩
  source_mem a := p.map_source a |>.symm
  target_mem a := p.map_target a |>.symm

@[simp] theorem source_part (p : Q.Covering K3) (v : Q.Vert) :
    v ∈ (bipartition p).sources ↔ p.vertex v = false := Iff.rfl

@[simp] theorem sink_part (p : Q.Covering K3) (v : Q.Vert) :
    v ∈ (bipartition p).sinks ↔ p.vertex v = true := Iff.rfl

/-- Definition 7.75. Finite-support dimension vectors with total dimensions (a,b). -/
def CovDim (p : Q.Covering K3) (a b : ℕ) : Set (DimVecFin Q) :=
  KroneckerManuscriptQuiverDefinitions.CovDim (bipartition p) a b

/-- Definition 7.75. The manuscript weight θ_(p,a,b), with sign a*SnkDim-b*SrcDim. -/
def theta (p : Q.Covering K3) (a b : ℕ) (d : DimVecFin Q) : ℤ :=
  CoverWeight (bipartition p) a b d

theorem theta_zero (p : Q.Covering K3) (a b : ℕ) (d : DimVecFin Q)
    (hd : d ∈ CovDim p a b) : theta p a b d = 0 :=
  compatible_weight_zero (bipartition p) a b d hd

/-- Definition 7.75. Existence of a representation with dimension vector d and finite support
that satisfies the positive-weight stability convention of Definition 7.27. -/
def HasStableRepresentation (p : Q.Covering K3) (d : DimVecFin Q) : Prop :=
  ∃ R : Representation Q, R.dimension = d.val ∧
    ∃ hR : R.support.Finite, KroneckerManuscriptBipartiteStability.Stable (bipartition p) R hR

/-! ## Deck classes and their stable subset -/

/-- Definition 7.75 (`def:cover-dimension-classes`, p. 158): deck orbits of dimension vectors with totals (a,a+k). -/
def CovClass (p : Q.Covering K3) (a k : ℕ) : Set (Set (Q.Vert → ℕ)) :=
  {A | ∃ d ∈ CovDim p a (a+k), Quiver.DeckClass p.toHom d.val = A}

/-- Definition 7.75. The classes that contain a dimension vector admitting a stable representation. -/
def StCovClass (p : Q.Covering K3) (a k : ℕ) : Set (Set (Q.Vert → ℕ)) :=
  {A | ∃ d ∈ CovDim p a (a+k), HasStableRepresentation p d ∧
    Quiver.DeckClass p.toHom d.val = A}

theorem StCovClass_subset (p : Q.Covering K3) (a k : ℕ) :
    StCovClass p a k ⊆ CovClass p a k := by
  rintro A ⟨d,hd,_,hA⟩
  exact ⟨d,hd,hA⟩

/-! ## Transport by deck transformations -/

/-- Definition 7.63(2). Transport the dimension vector by the inverse vertex map of δ. -/
def deckAction (p : Q.Covering K3) (δ : Quiver.Deck p.toHom)
    (d : DimVecFin Q) : DimVecFin Q :=
  ⟨Quiver.DeckAction δ d.val,Quiver.deck_action_finite_support δ d.val d.property⟩

theorem deck_preserves_parts (p : Q.Covering K3) (δ : Quiver.Deck p.toHom) (v : Q.Vert) :
    (δ.iso.vertexEquiv v ∈ (bipartition p).sources ↔ v ∈ (bipartition p).sources) ∧
    (δ.iso.vertexEquiv v ∈ (bipartition p).sinks ↔ v ∈ (bipartition p).sinks) := by
  simp only [source_part,sink_part,δ.vertex_over,iff_self,and_self]

theorem deckAction_mem_class (p : Q.Covering K3) (δ : Quiver.Deck p.toHom)
    (d : DimVecFin Q) : (deckAction p δ d).val ∈ Quiver.DeckClass p.toHom d.val :=
  ⟨δ,rfl⟩

end KroneckerManuscriptCoverClasses
