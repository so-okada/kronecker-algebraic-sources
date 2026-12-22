import KroneckerInsertionOccurrenceAssembly
import KroneckerBalanceTraceCorrespondence

/-! Geometric insertion and deletion in §4. Insertion uses connectedness.
Deletion carries the grading and precursor to the surviving geometric edges. Finite occurrence indices are zero-based. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerGeometricInsertionPrecursor
open KroneckerPaperPaths
open KroneckerPaperPathGradings (Horizontal Vertical edgeIndex)
open KroneckerNaturalPathGradings (Grading bounded)
open KroneckerInsertionOccurrenceAssembly
open KroneckerPrecursorDeletion

/-- The literal inserted step sequence, indexed without a chosen enumeration. -/
def insertedPath (Y : TNEPath) (q : Fin (Y.steps.length+1)) : TNEPath :=
  ofSteps (List.ofFn (Fin.insertNth (α := fun _ => Bool) q false Y.steps.get)) Y.origin

@[simp] theorem inserted_length (Y : TNEPath) (q : Fin (Y.steps.length+1)) :
    (insertedPath Y q).steps.length = Y.steps.length+1 := by simp [insertedPath]

theorem ofFn_insertNth {α : Type*} (s : List α) (b : α) (q : Fin (s.length+1)) :
    List.ofFn (q.insertNth b s.get) = s.take q.val ++ b :: s.drop q.val := by
  have hq : q.val ≤ s.length := by omega
  apply List.ext_getElem (by simp [hq]; omega)
  intro i hi hj
  rw [List.getElem_ofFn hi]
  by_cases hb : i < q.val
  · rw [Fin.insertNth_apply_below (show (⟨i, by simpa using hi⟩ : Fin (s.length+1)) < q from hb)]
    simp [min_eq_left hq, hb, List.get_eq_getElem]
  · by_cases he : i = q.val
    · subst i
      simp [min_eq_left hq]
    · have ha : q.val < i := by omega
      rw [Fin.insertNth_apply_above (show q < (⟨i, by simpa using hi⟩ : Fin (s.length+1)) from ha)]
      have hz : i-q.val ≠ 0 := by omega
      simp [List.getElem_append, min_eq_left hq, hb, List.get_eq_getElem]
      simp [List.getElem_cons, hz, show q.val + (i-q.val-1) = i-1 by omega]

/-- The indexed path is exactly prefix, one vertical edge, and translated suffix. -/
theorem insertedPath_eq (Y : TNEPath) (q : Fin (Y.steps.length+1)) (hq : 0 < q.val) :
    insertedPath Y q = KroneckerPaperPaths.insert Y q.val (ofSteps [false] 0) := by
  apply TNEPath.ext
  · simpa [insertedPath, KroneckerPaperPaths.insert, List.append_assoc] using
      ofFn_insertNth Y.steps false q
  · have hy : Y.steps ≠ [] := by
      have hl : 0 < Y.steps.length := by have := q.isLt; omega
      intro h
      simp [h] at hl
    have hn : List.ofFn (Fin.insertNth (α := fun _ => Bool) q false Y.steps.get) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
    simp [insertedPath, KroneckerPaperPaths.insert, ofSteps, hy, Nat.ne_of_gt hq]

def edgeIndexEquiv (Y : TNEPath) (q : Fin (Y.steps.length+1)) :
    GeomEdge (insertedPath Y q) ≃ Fin (Y.steps.length+1) :=
  (edgeEquiv (insertedPath Y q)).symm.trans (finCongr (inserted_length Y q))

@[simp] theorem edge_index (Y : TNEPath) (q : Fin (Y.steps.length+1))
    (e : GeomEdge (insertedPath Y q)) : (edgeIndexEquiv Y q e).val = edgeIndex e := rfl

theorem inserted_step (Y : TNEPath) (q : Fin (Y.steps.length+1))
    (e : GeomEdge (insertedPath Y q)) :
    (insertedPath Y q).steps.get ((edgeEquiv _).symm e) =
      Fin.insertNth (α := fun _ => Bool) q false Y.steps.get (edgeIndexEquiv Y q e) := by
  exact List.get_ofFn _ _

abbrev oldWord {Y : TNEPath} (g : Grading Y) :=
  KroneckerPaperPathGradings.occurrenceWord (bounded g)

abbrev newWord {Y : TNEPath} (g : Grading Y)
    (root : KroneckerPredecessor.Horizontal (oldWord g)) (q : Fin (Y.steps.length+1)) :=
  insertedWord (oldWord g) root q

theorem newWord_direction {Y : TNEPath} (g : Grading Y)
    (root : KroneckerPredecessor.Horizontal (oldWord g)) (q : Fin (Y.steps.length+1))
    (i : Fin (Y.steps.length+1)) :
    KroneckerPredecessor.IsHorizontal (newWord g root q) i ↔
      Fin.insertNth (α := fun _ => Bool) q false Y.steps.get i = true := by
  induction i using Fin.succAboveCases q with
  | x => simp [newWord]
  | p i => simp [newWord, KroneckerPaperPathGradings.occurrenceWord_horizontal]

def newHorizontalEquiv {Y : TNEPath} (g : Grading Y)
    (root : KroneckerPredecessor.Horizontal (oldWord g)) (q : Fin (Y.steps.length+1)) :
    Horizontal (insertedPath Y q) ≃ KroneckerPredecessor.Horizontal (newWord g root q) :=
  (edgeIndexEquiv Y q).subtypeEquiv (fun e => by
    rw [newWord_direction, inserted_step])

def newVerticalEquiv {Y : TNEPath} (g : Grading Y)
    (root : KroneckerPredecessor.Horizontal (oldWord g)) (q : Fin (Y.steps.length+1)) :
    Vertical (insertedPath Y q) ≃ KroneckerPredecessor.Vertical (newWord g root q) :=
  (edgeIndexEquiv Y q).subtypeEquiv (fun e => by
    rw [newWord_direction, inserted_step]
    cases Fin.insertNth (α := fun _ => Bool) q false Y.steps.get (edgeIndexEquiv Y q e) <;> simp)

def insertedGrading {Y : TNEPath} (g : Grading Y)
    (root : KroneckerPredecessor.Horizontal (oldWord g)) (q : Fin (Y.steps.length+1)) :
    Grading (insertedPath Y q) := fun e => (newWord g root q (edgeIndexEquiv Y q e)).grade

def geometricAssignment {Y : TNEPath} (g : Grading Y)
    (root : KroneckerPredecessor.Horizontal (oldWord g)) (q : Fin (Y.steps.length+1))
    (p : KroneckerPredecessor.Vertical (oldWord g) → KroneckerPredecessor.Horizontal (oldWord g)) :
    Vertical (insertedPath Y q) → Horizontal (insertedPath Y q) :=
  fun v => (newHorizontalEquiv g root q).symm
    (assignment (oldWord g) root q p (newVerticalEquiv g root q v))

/-- The added edge and copied edges in the literal path. -/
def addedEdge (Y : TNEPath) (q : Fin (Y.steps.length+1)) : GeomEdge (insertedPath Y q) :=
  (edgeIndexEquiv Y q).symm q

def copiedEdge (Y : TNEPath) (q : Fin (Y.steps.length+1))
    (e : GeomEdge Y) : GeomEdge (insertedPath Y q) :=
  (edgeIndexEquiv Y q).symm (q.succAbove ((edgeEquiv Y).symm e))

@[simp] theorem grade_added {Y : TNEPath} (g : Grading Y)
    (root : KroneckerPredecessor.Horizontal (oldWord g)) (q : Fin (Y.steps.length+1)) :
    insertedGrading g root q (addedEdge Y q) = 0 := by
  simp [insertedGrading, addedEdge, newWord, KroneckerStack.Edge.grade]

theorem grade_copied {Y : TNEPath} (g : Grading Y)
    (root : KroneckerPredecessor.Horizontal (oldWord g)) (q : Fin (Y.steps.length+1))
    (e : GeomEdge Y) :
    insertedGrading g root q (copiedEdge Y q e) =
      g e + if (edgeEquiv Y).symm e = root.val then 1 else 0 := by
  simp only [insertedGrading, copiedEdge, Equiv.apply_symm_apply, newWord, word_copy]
  have hg : (oldWord g ((edgeEquiv Y).symm e)).grade = g e := by
    simp [oldWord, bounded]
  split_ifs
  · change (oldWord g ((edgeEquiv Y).symm e)).grade+1 = g e+1
    rw [hg]
  · simpa using hg

def copiedHorizontal {Y : TNEPath} (g : Grading Y)
    (root : KroneckerPredecessor.Horizontal (oldWord g)) (q : Fin (Y.steps.length+1))
    (x : KroneckerPredecessor.Horizontal (oldWord g)) : Horizontal (insertedPath Y q) :=
  (newHorizontalEquiv g root q).symm (horizontalEquiv (oldWord g) root q x)

def insertedVertical {Y : TNEPath} (g : Grading Y)
    (root : KroneckerPredecessor.Horizontal (oldWord g)) (q : Fin (Y.steps.length+1))
    (v : Option (KroneckerPredecessor.Vertical (oldWord g))) : Vertical (insertedPath Y q) :=
  (newVerticalEquiv g root q).symm (verticalEquiv (oldWord g) root q v)

/-- The geometric map is the explicit endpoint cycle, on the actual copied edges. -/
theorem geometricAssignment_formula {Y : TNEPath} (g : Grading Y)
    (root : KroneckerPredecessor.Horizontal (oldWord g)) (q : Fin (Y.steps.length+1))
    (p : KroneckerPredecessor.Vertical (oldWord g) → KroneckerPredecessor.Horizontal (oldWord g))
    (v : Option (KroneckerPredecessor.Vertical (oldWord g))) :
    geometricAssignment g root q p (insertedVertical g root q v) =
      copiedHorizontal g root q (KroneckerInsertionPrecursorHelpers.inserted p root
        (KroneckerInsertionPrecursorAssembly.chain (fun x => x.val.val) (fun w => w.val.val)
          p root q.val) v) := by
  simp [geometricAssignment, insertedVertical, assignment, copiedHorizontal]

/-- No chain, fiber, parent, debt, or local-rule contracts are assumed here. -/
theorem geometricAssignment_isHPrecursor {Y : TNEPath} (g : Grading Y)
    (p : KroneckerPredecessor.Vertical (oldWord g) → KroneckerPredecessor.Horizontal (oldWord g))
    (hp : KroneckerPredecessor.IsHorizontalPredecessor (oldWord g) p)
    (hc : KroneckerNaturalPathGradings.ConnectedGrading g)
    (root : KroneckerPredecessor.Horizontal (oldWord g)) (hr : root.val.val = 0)
    (q : Fin (Y.steps.length+1)) (hq0 : 0 < q.val) (hqn : q.val < Y.steps.length) :
    KroneckerNaturalPathGradings.IsHPrecursor (insertedGrading g root q)
      (geometricAssignment g root q p) := by
  classical
  let : Fintype (Vertical (insertedPath Y q)) :=
    Fintype.ofEquiv _ (newVerticalEquiv g root q).symm
  have hc' : KroneckerPaperConnected.FiniteConnected (oldWord g) := by
    unfold oldWord
    rw [KroneckerBalanceTraceCorrespondence.geometricWord_eq]
    exact hc
  have hp' := (occurrence_precursor _ _).mp (assignment_isPrecursor (oldWord g) p hp hc' root hr q hq0 hqn)
  apply (natural_precursor_iff _ _ _).mpr
  apply reindex_precursor (newHorizontalEquiv g root q).symm (newVerticalEquiv g root q).symm
    _ _ _ _ _ _ ?_ ?_ ?_ _ hp'
  · intro x
    have h := congrArg (fun a => a.val.val) ((newHorizontalEquiv g root q).apply_symm_apply x)
    exact h
  · intro v
    have h := congrArg (fun a => a.val.val) ((newVerticalEquiv g root q).apply_symm_apply v)
    exact h
  · intro x
    have h := congrArg (fun a => (newWord g root q a.val).grade)
      ((newHorizontalEquiv g root q).apply_symm_apply x)
    exact h

/-- Connectedness alone supplies the original map and first horizontal edge.
The conclusion is the explicitly defined insertion assignment on the literal path. -/
theorem connected_assembly {Y : TNEPath} (g : Grading Y)
    (hc : KroneckerNaturalPathGradings.ConnectedGrading g)
    (q : Fin (Y.steps.length+1)) (hq0 : 0 < q.val) (hqn : q.val < Y.steps.length) :
    ∃ (root : KroneckerPredecessor.Horizontal (oldWord g))
      (p : KroneckerPredecessor.Vertical (oldWord g) → KroneckerPredecessor.Horizontal (oldWord g)),
      root.val.val = 0 ∧ KroneckerPredecessor.IsHorizontalPredecessor (oldWord g) p ∧
      insertedPath Y q = KroneckerPaperPaths.insert Y q.val (ofSteps [false] 0) ∧
      KroneckerNaturalPathGradings.IsHPrecursor (insertedGrading g root q)
        (geometricAssignment g root q p) := by
  have hc' : KroneckerPaperConnected.FiniteConnected (oldWord g) := by
    unfold oldWord
    rw [KroneckerBalanceTraceCorrespondence.geometricWord_eq]
    exact hc
  obtain ⟨P, hP, _, x, v, hn, hx, _⟩ := hc'
  let p : KroneckerPredecessor.Vertical (oldWord g) → KroneckerPredecessor.Horizontal (oldWord g) :=
    fun w => ⟨P w.val, (hP w.val w.val.isLt w.property).1⟩
  have hp : KroneckerPredecessor.IsHorizontalPredecessor (oldWord g) p := by
    apply KroneckerPredecessor.valid_congr hP
    intro w _ hw
    simp [KroneckerPredecessor.extend, hw, p]
  let root : KroneckerPredecessor.Horizontal (oldWord g) := ⟨x, hn.start_horizontal⟩
  exact ⟨root, p, hx, hp, insertedPath_eq Y q hq0,
    geometricAssignment_isHPrecursor g p hp hc root hx q hq0 hqn⟩

#print axioms connected_assembly
end KroneckerGeometricInsertionPrecursor

namespace KroneckerPrecursorDeletion
open KroneckerPaperPaths
open KroneckerPaperPathGradings (Horizontal Vertical edgeIndex)
open KroneckerNaturalPathGradings (Grading IsHPrecursor)
open KroneckerInsertionOccurrenceAssembly
variable {Z : TNEPath} (v : Vertical Z)

/-- The literal deletion in Lemma 4.5. -/
abbrev deleted := deleteVertical Z ((edgeEquiv Z).symm v.val) v.property

private theorem deleted_length : (deleted v).steps.length + 1 = Z.steps.length := by
  have h := ((edgeEquiv Z).symm v.val).isLt
  simp only [deleted,deleteVertical_steps,List.length_append,List.length_take,List.length_drop]
  omega

private theorem edgeIndex_injective (P : TNEPath) :
    Function.Injective (edgeIndex (P:=P)) :=
  fun _ _ h => (edgeEquiv P).symm.injective (Fin.ext h)

private theorem edgeIndex_lt {P : TNEPath} (e : GeomEdge P) :
    edgeIndex e < P.steps.length := ((edgeEquiv P).symm e).isLt

private def compressedEdge (e : {e : GeomEdge Z // e ≠ v.val}) : GeomEdge (deleted v) :=
  edgeEquiv (deleted v) ⟨compress (edgeIndex v.val) (edgeIndex e.val), by
    have h := deleted_length v
    have hi := edgeIndex_lt e.val
    have hr := edgeIndex_lt v.val
    have hn := (edgeIndex_injective Z).ne e.property
    unfold compress
    split <;> omega⟩

private theorem compressed_index (e : {e : GeomEdge Z // e ≠ v.val}) :
    edgeIndex (compressedEdge v e) = compress (edgeIndex v.val) (edgeIndex e.val) := by
  simp only [edgeIndex, compressedEdge, Equiv.symm_apply_apply]

/-- The bijection τᵥ of Lemma 4.5, including deletion at either endpoint. -/
def tau : {e : GeomEdge Z // e ≠ v.val} ≃ GeomEdge (deleted v) := by
  refine Equiv.ofBijective (compressedEdge v) ⟨?_,?_⟩
  · intro e f he
    have h := congrArg edgeIndex he
    rw [compressed_index,compressed_index] at h
    have he' := (edgeIndex_injective Z).ne e.property
    have hf' := (edgeIndex_injective Z).ne f.property
    apply Subtype.ext
    apply edgeIndex_injective Z
    unfold compress at h
    split_ifs at h <;> omega
  · intro y
    let i := if edgeIndex y < edgeIndex v.val then edgeIndex y else edgeIndex y + 1
    have hi : i < Z.steps.length := by
      have hd := deleted_length v
      have hy := edgeIndex_lt y
      unfold i
      split <;> omega
    let e := edgeEquiv Z ⟨i,hi⟩
    have he : edgeIndex e = i := by simp [e,edgeIndex]
    have hn : e ≠ v.val := by
      intro h
      rw [h] at he
      unfold i at he
      split at he <;> omega
    refine ⟨⟨e,hn⟩,edgeIndex_injective _ ?_⟩
    rw [compressed_index]
    change compress _ (edgeIndex e) = _
    rw [he]
    unfold compress i
    split_ifs <;> omega

theorem tau_index (e : {e : GeomEdge Z // e ≠ v.val}) :
    edgeIndex (tau v e) = compress (edgeIndex v.val) (edgeIndex e.val) :=
  compressed_index v e

private theorem get_compressed (s t : List Bool) (r i : Fin s.length) (j : Fin t.length)
    (ht : t = s.take r.val ++ s.drop (r.val + 1)) (hne : i.val ≠ r.val)
    (hj : j.val = compress r.val i.val) : t.get j = s.get i := by
  subst t
  have hr : (s.take r.val).length = r.val := by
    rw [List.length_take, min_eq_left (Nat.le_of_lt r.isLt)]
  simp only [List.get_eq_getElem]
  unfold compress at hj
  split at hj
  · rw [List.getElem_append_left (by omega), List.getElem_take]
    congr 1
  · rw [List.getElem_append_right (by omega), List.getElem_drop]
    congr 1
    omega

theorem tau_direction (e : {e : GeomEdge Z // e ≠ v.val}) :
    (deleted v).steps.get ((edgeEquiv _).symm (tau v e)) =
      Z.steps.get ((edgeEquiv Z).symm e.val) :=
  get_compressed _ _ ((edgeEquiv Z).symm v.val) _ _ (deleteVertical_steps _ _ _)
    ((edgeIndex_injective Z).ne e.property) (tau_index v e)

private def keepH (x : Horizontal Z) : {e : GeomEdge Z // e ≠ v.val} :=
  ⟨x.val, by
    intro h
    have hh := x.property
    rw [h,v.property] at hh
    cases hh⟩

private def keepV (w : {w : Vertical Z // w ≠ v}) : {e : GeomEdge Z // e ≠ v.val} :=
  ⟨w.val.val,fun h => w.property (Subtype.ext h)⟩

/-- Lemma 4.5. Restriction of τᵥ to all horizontal edges. -/
def tauH : Horizontal Z ≃ Horizontal (deleted v) := by
  refine Equiv.ofBijective (fun x => ⟨tau v (keepH v x),
    (tau_direction v (keepH v x)).trans x.property⟩) ⟨?_,?_⟩
  · intro x y h
    have he : keepH v x = keepH v y := (tau v).injective (congrArg Subtype.val h)
    have hv := congrArg Subtype.val he
    exact Subtype.ext hv
  · intro y
    obtain ⟨e,he⟩ := (tau v).surjective y.val
    have h := tau_direction v e
    rw [he,y.property] at h
    exact ⟨⟨e.val,h.symm⟩,Subtype.ext he⟩

/-- Lemma 4.5. Restriction of τᵥ to the surviving vertical edges. -/
def tauV : {w : Vertical Z // w ≠ v} ≃ Vertical (deleted v) := by
  refine Equiv.ofBijective (fun w => ⟨tau v (keepV v w),
    (tau_direction v (keepV v w)).trans w.val.property⟩) ⟨?_,?_⟩
  · intro w z h
    have he : keepV v w = keepV v z := (tau v).injective (congrArg Subtype.val h)
    have hv := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext hv)
  · intro y
    obtain ⟨e,he⟩ := (tau v).surjective y.val
    have h := tau_direction v e
    rw [he,y.property] at h
    exact ⟨⟨⟨e.val,h.symm⟩,fun h' => e.property (congrArg Subtype.val h')⟩,Subtype.ext he⟩

variable (g : Grading Z) (p : Vertical Z → Horizontal Z)

/-- The grading gᵥ⁻ on the path after deletion in Lemma 4.5. -/
def deletedGrading : Grading (deleted v) :=
  fun y => lower g (p v).val ((tau v).symm y).val

theorem deletedGrading_tau (e : {e : GeomEdge Z // e ≠ v.val}) :
    deletedGrading v g p (tau v e) = lower g (p v).val e.val := by
  simp only [deletedGrading,Equiv.symm_apply_apply]

/-- Lemma 4.5. The precursor on Del(Z,v) is the transported restriction
of the original precursor, for arbitrary natural grades. -/
theorem deleted_precursor (hp : IsHPrecursor g p) :
    ∃ q : Vertical (deleted v) → Horizontal (deleted v),
      IsHPrecursor (deletedGrading v g p) q ∧
      ∀ w : {w : Vertical Z // w ≠ v}, q (tauV v w) = tauH v (p w.val) := by
  classical
  let : Fintype (GeomEdge Z) := Fintype.ofEquiv _ (edgeEquiv Z)
  let : Fintype (Vertical (deleted v)) := Fintype.ofEquiv _ (tauV v)
  refine ⟨fun w => tauH v (p ((tauV v).symm w).val),?_,fun w => by
    simp only [Equiv.symm_apply_apply]⟩
  apply (natural_precursor_iff _ _ _).mpr
  refine reindex_precursor (tauH v) (tauV v) _ _ _ _ _ _ ?_ ?_ ?_ _
    (geometric_erasure Z g p hp v)
  · exact fun x => tau_index v (keepH v x)
  · exact fun w => tau_index v (keepV v w)
  · intro x
    change deletedGrading v g p (tau v (keepH v x)) = _
    rw [deletedGrading_tau]
    by_cases h : x = p v
    · subst x
      simp [lower,keepH]
    · simp [lower,keepH,h,show x.val ≠ (p v).val from fun he => h (Subtype.ext he)]

end KroneckerPrecursorDeletion
