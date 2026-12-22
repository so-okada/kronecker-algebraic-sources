import KroneckerUniversalCoverStableIndex
import KroneckerStableSupportTypedConnectivity

/-! Actual manuscript graph walks and typed quiver walks have the same
connectedness relation. Full induced supports use the same vertices and arrows. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerManuscriptWalkConnectivity
open KroneckerManuscriptQuiverDefinitions KroneckerAbelianCover
open KroneckerFiniteSupportDeckRepresentationTransport KroneckerTypedQuiverMaps
open KroneckerFiniteSupportInducedQuiver KroneckerManuscriptCoverStableCoordinates
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : Quiver}

theorem typed_walk {u v : Q.Vert}
    (p : KroneckerManuscriptQuiverDefinitions.Graph.Walk Q.underlyingGraph u v) :
    Nonempty (LabeledWalk Q.source Q.target u v) := by
  refine KroneckerManuscriptQuiverDefinitions.Graph.Walk.rec
    (G := Q.underlyingGraph)
    (motive := fun u v _ => Nonempty (LabeledWalk Q.source Q.target u v))
    (fun u => ⟨.nil u⟩) ?_ p
  intro u v w a h p ih
  obtain ⟨t⟩ := ih
  rcases Sym2.eq_iff.mp h with h|h
  · rcases h with ⟨h1,h2⟩
    change Q.source a=u at h1
    change Q.target a=v at h2
    subst u; subst v
    exact ⟨LabeledWalk.forward a t⟩
  · rcases h with ⟨h1,h2⟩
    change Q.source a=v at h1
    change Q.target a=u at h2
    subst u; subst v
    exact ⟨LabeledWalk.backward a t⟩

theorem graph_walk {u v : Q.Vert} (p : LabeledWalk Q.source Q.target u v) :
    Nonempty (KroneckerManuscriptQuiverDefinitions.Graph.Walk Q.underlyingGraph u v) := by
  induction p with
  | nil u => exact ⟨KroneckerManuscriptQuiverDefinitions.Graph.Walk.nil (G := Q.underlyingGraph) u⟩
  | forward a p ih =>
    obtain ⟨t⟩ := ih
    exact ⟨KroneckerManuscriptQuiverDefinitions.Graph.Walk.cons (G := Q.underlyingGraph) a rfl t⟩
  | backward a p ih =>
    obtain ⟨t⟩ := ih
    exact ⟨KroneckerManuscriptQuiverDefinitions.Graph.Walk.cons (G := Q.underlyingGraph) a Sym2.eq_swap t⟩

theorem connected_iff : Q.Connected ↔
    ∀ u v, Nonempty (LabeledWalk Q.source Q.target u v) := by
  constructor
  · intro h u v
    obtain ⟨p⟩ := h u v
    exact typed_walk p
  · intro h u v
    obtain ⟨p⟩ := h u v
    exact graph_walk p

theorem tree_walks (hQ : Q.underlyingGraph.IsTree) (u v : Q.Vert) :
    Nonempty (LabeledWalk Q.source Q.target u v) := by
  obtain ⟨hs,ht⟩ := hQ
  obtain ⟨p⟩ := ht.connected.preconnected u v
  induction p with
  | nil => exact ⟨.nil _⟩
  | @cons u v w h p ih =>
    obtain ⟨t⟩ := ih
    obtain ⟨a,ha⟩ := h
    rcases Sym2.eq_iff.mp ha with h|h
    · rcases h with ⟨h1,h2⟩
      change Q.source a=u at h1
      change Q.target a=v at h2
      subst u; subst v
      exact ⟨LabeledWalk.forward a t⟩
    · rcases h with ⟨h1,h2⟩
      change Q.source a=v at h1
      change Q.target a=u at h2
      subst u; subst v
      exact ⟨LabeledWalk.backward a t⟩

def isoMap {A B : TypedQuiver} (f : TypedQuiverIso A B) : QuiverMap A B :=
  ⟨f.vertexEquiv,f.arrowEquiv,f.map_source,f.map_target⟩

theorem connected_iso {Q R : Quiver} (f : Q.Iso R) (hQ : Q.Connected) : R.Connected := by
  apply connected_iff.mpr
  intro u v
  obtain ⟨p⟩ := connected_iff.mp hQ (f.vertexEquiv.symm u) (f.vertexEquiv.symm v)
  have h := (isoMap f).walk p
  simpa only [isoMap,Equiv.apply_symm_apply] using Nonempty.intro h

def supportIso (d : DimVecFin Q) :
    TypedQuiverIso (supportQuiver Q.toTyped (vector d))
      (Q.fullSubquiver (VecSupp d.val)).toTyped where
  vertexEquiv := (Equiv.refl Q.Vert).subtypeEquiv (fun v => by
    simp only [Equiv.refl_apply,Finsupp.mem_support_iff,vector_apply,VecSupp,Set.mem_ofPred_eq]
    omega)
  arrowEquiv := (Equiv.refl Q.Edge).subtypeEquiv (fun a => by
    simp only [Equiv.refl_apply,Finsupp.mem_support_iff,vector_apply,VecSupp,Set.mem_ofPred_eq]
    omega)
  map_source _ := rfl
  map_target _ := rfl

/-- Connectedness of the actual induced subquiver, not an assumed property
of a selected coordinate or stable-class representative. -/
theorem support_connected_iff (d : DimVecFin Q) :
    (Q.fullSubquiver (VecSupp d.val)).Connected ↔
      ∀ u v : (supportQuiver Q.toTyped (vector d)).V,
        Nonempty (LabeledWalk (supportQuiver Q.toTyped (vector d)).source
          (supportQuiver Q.toTyped (vector d)).target u v) := by
  constructor
  · intro h
    exact connected_iff.mp (connected_iso (R := Quiver.ofTyped (supportQuiver Q.toTyped (vector d))) (supportIso d).symm h)
  · intro h
    exact connected_iso (Q := Quiver.ofTyped (supportQuiver Q.toTyped (vector d))) (supportIso d) (connected_iff.mpr h)

end KroneckerManuscriptWalkConnectivity
