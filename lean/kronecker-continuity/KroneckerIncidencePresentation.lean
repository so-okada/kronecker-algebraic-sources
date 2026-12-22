import KroneckerGraphClaimTransport
import KroneckerManuscriptGraphHom

/-! Relabel an incidence table by actual vertices and edges of a graph.
This keeps the edge map, including its color, when passing to a simple graph. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open KroneckerManuscriptQuiverDefinitions
attribute [local instance] Classical.propDecidable Classical.decEq
namespace KroneckerIncidencePresentation
open SimpleGraph KroneckerBipartiteIncidence KroneckerProperColoredReflection
variable {I J : Type} {R : I → J → Prop}

abbrev Pair (R : I → J → Prop) := {p : I × J // R p.1 p.2}

@[reducible] def quiver (C : ProperColoring R) : ColoredQuiver (Fin 3) :=
  ⟨{ Vert := I ⊕ J
     Edge := Pair R
     delta a := (.inl a.val.1,.inr a.val.2) },
    fun a => C.color a.val.1 a.val.2 a.property⟩

structure Presentation (G : Graph) (R : I → J → Prop) where
  vert : G.Vert ≃ I ⊕ J
  edge : G.Edge ≃ Pair R
  ends : ∀ e, Sym2.map vert (G.boundary e) =
    s(Sum.inl (edge e).val.1,Sum.inr (edge e).val.2)

namespace Presentation
variable {G : Graph} (F : Presentation G R)
private theorem mapPair (x y : G.Vert) : Sym2.map F.vert s(x,y) = s(F.vert x,F.vert y) := rfl

include F in
theorem simple : G.IsSimple := by
  constructor
  · intro e v he
    have h := F.ends e
    rw [he,mapPair] at h
    rcases Sym2.eq_iff.mp h with h|h <;> cases h.1.symm.trans h.2
  · intro e f h
    have he := (F.ends e).symm.trans ((congrArg (Sym2.map F.vert) h).trans (F.ends f))
    rcases Sym2.eq_iff.mp he with he|he
    · exact F.edge.injective (Subtype.ext (Prod.ext (Sum.inl.inj he.1) (Sum.inr.inj he.2)))
    · cases he.1

def simpleIso : G.simpleGraph F.simple ≃g incidenceGraph R where
  toEquiv := F.vert
  map_rel_iff' := by
    intro x y
    change (incidenceGraph R).Adj (F.vert x) (F.vert y) ↔ ∃ e, G.boundary e = s(x,y)
    constructor
    · intro h
      suffices ∃ p : Pair R, s(Sum.inl p.val.1,Sum.inr p.val.2) = s(F.vert x,F.vert y) by
        obtain ⟨p,hp⟩ := this
        obtain ⟨e,rfl⟩ := F.edge.surjective p
        refine ⟨e,?_⟩
        have he := (F.ends e).trans hp
        exact Sym2.map.injective F.vert.injective he
      cases hx : F.vert x <;> cases hy : F.vert y <;> rw [hx,hy] at h
      · exact False.elim h
      · exact ⟨⟨(_,_),h⟩,rfl⟩
      · exact ⟨⟨(_,_),h⟩,Sym2.eq_swap⟩
      · exact False.elim h
    · rintro ⟨e,he⟩
      have h := F.ends e
      rw [he,mapPair] at h
      rcases Sym2.eq_iff.mp h with h|h <;> rw [h.1,h.2] <;> exact (F.edge e).property

include F in
theorem tree (h : (incidenceGraph R).IsTree) : G.IsTree :=
  ⟨F.simple,F.simpleIso.isTree_iff.mpr h⟩

theorem proper (C : ProperColoring R) (c : G.Edge → Fin 3)
    (hc : ∀ e, C.color (F.edge e).val.1 (F.edge e).val.2 (F.edge e).property = c e) :
    G.ProperEdgeColoring c := by
  refine ⟨F.simple,?_⟩
  intro e f u v w he hf hne hcol
  have h := F.ends e
  have k := F.ends f
  rw [he,mapPair] at h
  rw [hf,mapPair] at k
  apply hne
  apply F.edge.injective
  have hco := (hc e).trans (hcol.trans (hc f).symm)
  suffices ∀ p q : Pair R, C.color p.val.1 p.val.2 p.property =
      C.color q.val.1 q.val.2 q.property →
      (p.val.1 = q.val.1 ∨ p.val.2 = q.val.2) → p = q by
    apply this _ _ hco
    rcases Sym2.eq_iff.mp h with h|h <;> rcases Sym2.eq_iff.mp k with k|k
    · exact .inl (Sum.inl.inj (h.1.symm.trans k.1))
    · cases h.1.symm.trans k.1
    · cases h.1.symm.trans k.1
    · exact .inr (Sum.inr.inj (h.1.symm.trans k.1))
  rintro ⟨⟨i,j⟩,hij⟩ ⟨⟨k,l⟩,hkl⟩ h' heq
  change i = k ∨ j = l at heq
  rcases heq with rfl|rfl
  · exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val
      (C.at_source i (a₁:=⟨j,hij⟩) (a₂:=⟨l,hkl⟩) h')))
  · exact Subtype.ext (Prod.ext (congrArg Subtype.val
      (C.at_sink j (a₁:=⟨i,hij⟩) (a₂:=⟨k,hkl⟩) h')) rfl)
end Presentation

def under {Q : ColoredQuiver (Fin 3)} {C : ProperColoring R}
    (e : Q.Iso (quiver C)) : Presentation Q.1.UnderG R where
  vert := e.quiverIso.vertexEquiv
  edge := (Quiver.underGIso Q.1).edgeEquiv.trans e.quiverIso.arrowEquiv
  ends a := congrArg₂ Sym2.mk (e.quiverIso.map_source a.arrow).symm (e.quiverIso.map_target a.arrow).symm

end KroneckerIncidencePresentation
