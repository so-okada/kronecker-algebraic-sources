import KroneckerNaturalNodes
import KroneckerInsertionPrecursorHelpers

/-! The parent assertion for consecutive members of the complete active-node
chain in Lemma 4.2(1). Boundary q is unchanged by the zero-based edge encoding. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerActiveNodeParents
open KroneckerPaperPaths
open KroneckerPaperPathGradings (Horizontal Vertical edgeIndex nodeEdges Ancestor assignmentCount)
open KroneckerNaturalPathGradings
variable {P : TNEPath} {g : Grading P} {p : Vertical P → Horizontal P}

private theorem first_injective : Function.Injective (fun X : Node g p => X.first) := by
  intro X Y h
  have hxy := Y.isNode.2.2 X.last (X.isNode.1.trans h)
  have hyx := X.isNode.2.2 Y.last (Y.isNode.1.trans h.symm)
  have hl : X.last = Y.last := by
    apply Subtype.ext
    apply (edgeEquiv P).symm.injective
    exact Fin.ext (Nat.le_antisymm hxy hyx)
  cases X; cases Y; cases h; cases hl; rfl

private theorem firstIndex_injective : Function.Injective
    (fun X : Node g p => edgeIndex X.first.val) := by
  intro X Y h
  apply first_injective
  apply Subtype.ext
  apply (edgeEquiv P).symm.injective
  exact Fin.ext h

/-- A node is active precisely when its interval crosses the insertion boundary. -/
theorem active_iff (hp : IsHPrecursor g p) (q : ℕ) (hq : q ≤ P.steps.length)
    (X : Node g p) :
    (edgeIndex X.first.val < q ∧ 0 < Debt g p X.first q) ↔
      edgeIndex X.first.val < q ∧ q ≤ edgeIndex X.last.val := by
  have hp' := (KroneckerPaperPathGradings.isPredecessor_iff (bounded g) p).mp
    ((KroneckerPaperPathGradings.isHPrecursor_iff (bounded g) p).mp hp)
  have hx := (KroneckerPaperPathGradings.isNode_iff (bounded g) p X.first X.last).mp X.isNode
  have h := KroneckerInsertionPrecursorHelpers.active_iff_ending hp' hx hq
  change KroneckerPredecessor.assignedBefore _ _ q _ < _ ↔ _ at h
  rw [←KroneckerPaperPathGradings.assignmentCount_occurrences] at h
  have hg (i : Fin P.steps.length) :
      (KroneckerPaperPathGradings.occurrenceWord (bounded g) i).grade =
        (bounded g (edgeEquiv P i)).val := by
    unfold KroneckerPaperPathGradings.occurrenceWord
    split <;> rfl
  rw [hg] at h
  have h' : assignmentCount p q X.first < g X.first.val ↔ q ≤ edgeIndex X.last.val := by
    simpa [KroneckerPaperPathGradings.horizontalEquiv,KroneckerPaperPathGradings.verticalEquiv,
      Equiv.subtypeEquiv,edgeIndex,bounded] using h

  unfold Debt
  constructor
  · rintro ⟨hx,hg⟩
    exact ⟨hx,h'.mp (by omega)⟩
  · rintro ⟨hx,hv⟩
    have hg := h'.mpr hv
    exact ⟨hx,by omega⟩

private theorem ancestor_first_lt (hp : IsHPrecursor g p) {X Y : Node g p}
    (h : Ancestor X Y) : edgeIndex X.first.val < edgeIndex Y.first.val := by
  have hle := (KroneckerPaperPathGradings.nodeEdges_subset_iff (g := bounded g) hp Y X).mp h.1
  by_contra hn
  have he : X = Y := firstIndex_injective (show edgeIndex X.first.val = edgeIndex Y.first.val by omega)
  subst Y
  exact (lt_irrefl _ h)

/-- The next member in any complete decreasing enumeration of H_q is the
parent, with Parent interpreted as strict ancestry with no intermediate node. -/
theorem consecutive_active_parent (hp : IsHPrecursor g p)
    (q c : ℕ) (hq : q ≤ P.steps.length) (A : Fin (c+1) → Node g p)
    (hactive : ∀ i, edgeIndex (A i).first.val < q ∧ 0 < Debt g p (A i).first q)
    (hcomplete : ∀ X : Node g p,
      edgeIndex X.first.val < q → 0 < Debt g p X.first q → ∃ i, A i = X)
    (horder : StrictAnti (fun i => edgeIndex (A i).first.val))
    (j : ℕ) (hj : j < c) : Parent (A ⟨j+1,by omega⟩) (A ⟨j,by omega⟩) := by
  let i : Fin (c+1) := ⟨j,by omega⟩
  let k : Fin (c+1) := ⟨j+1,by omega⟩
  have hik : i < k := by change j < j+1; omega
  have hi := (active_iff hp q hq (A i)).mp (hactive i)
  have hk := (active_iff hp q hq (A k)).mp (hactive k)
  have hki : edgeIndex (A k).first.val < edgeIndex (A i).first.val := horder hik
  have hsub : nodeEdges (A i) ⊆ nodeEdges (A k) := by
    rcases KroneckerPaperPathGradings.nodeEdges_laminar (g := bounded g) hp (A i) (A k) with hd|h|h
    · have he := (KroneckerPaperPathGradings.nodePath_mem_edge_iff
        (A i).first (A i).last ⟨q,lt_of_le_of_lt hi.2 ((edgeEquiv P).symm (A i).last.val).isLt⟩).mpr ⟨by change edgeIndex (A i).first.val ≤ q; omega, hi.2⟩
      have hf := (KroneckerPaperPathGradings.nodePath_mem_edge_iff
        (A k).first (A k).last ⟨q,lt_of_le_of_lt hi.2 ((edgeEquiv P).symm (A i).last.val).isLt⟩).mpr ⟨by change edgeIndex (A k).first.val ≤ q; omega, hk.2⟩
      exact False.elim (Set.disjoint_left.mp hd he hf)
    · exact h
    · have hb := (KroneckerPaperPathGradings.nodeEdges_subset_iff (g := bounded g) hp (A k) (A i)).mp h
      omega
  have hanc : Ancestor (A k) (A i) := by
    apply lt_of_le_of_ne hsub
    intro he
    have hb := (KroneckerPaperPathGradings.nodeEdges_subset_iff (g := bounded g) hp (A k) (A i)).mp he.symm.subset
    omega
  refine ⟨hanc,?_⟩
  rintro ⟨Z,hkZ,hZi⟩
  have hleft := ancestor_first_lt hp hkZ
  have hright := ancestor_first_lt hp hZi
  have hlast := (KroneckerPaperPathGradings.nodeEdges_subset_iff (g := bounded g) hp (A i) Z).mp hZi.1
  have hz : edgeIndex Z.first.val < q ∧ 0 < Debt g p Z.first q :=
    (active_iff hp q hq Z).mpr ⟨by omega,by omega⟩
  obtain ⟨l,hl⟩ := hcomplete Z hz.1 hz.2
  rw [←hl] at hleft hright
  have hil : i < l := horder.lt_iff_gt.mp hright
  have hlk : l < k := horder.lt_iff_gt.mp hleft
  change j < l.val at hil
  change l.val < j+1 at hlk
  omega

end KroneckerActiveNodeParents
