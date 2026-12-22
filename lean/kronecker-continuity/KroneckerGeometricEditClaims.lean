import KroneckerGeometricInsertionPrecursor
import KroneckerInsertionBalanceHelpers
import KroneckerRepairGeometry
import KroneckerRecolDeletion
import KroneckerRecolShell

/-!
# Path identities for run edits

Manuscript references include Lemma 4.3, Lemma 4.6.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
namespace KroneckerGeometricEditClaims
open KroneckerPaperPaths KroneckerNaturalPathGradings KroneckerExplicitShellCorrespondence
open KroneckerInsertionBalanceHelpers KroneckerRepairGeometry
open KroneckerPaperConnected (wordList nodeRun_balance connected_nodeRun nodeRun_connected)

theorem surplus_credit {Y : TNEPath} (g : Grading Y) :
    Surp Y g = KroneckerStack.credit (gradedWord Y g) - 1 := by
  unfold Surp
  rw [← gradedWord_boundary, List.take_of_length_le (by simp)]

/-- The two word equations record the grading rule at the root, at the
inserted vertical and on every copied edge. The cut is xs.length+1. -/
theorem insertion {Y W : TNEPath} (g : Grading Y) (f : Grading W)
    (hg : ConnectedGrading g) (a : ℕ) (xs ys : List KroneckerStack.Edge) (hy : ys ≠ [])
    (hY : gradedWord Y g = .H (a+1) :: (xs ++ ys))
    (hW : gradedWord W f = .H (a+2) :: (xs ++ .V 0 :: ys)) :
    (∀ (k : Fin (W.steps.length+1)) (l : Fin (Y.steps.length+1)),
      l.val = (if k.val ≤ xs.length+1 then k.val else k.val-1) →
      bBal f k = bBal g l) ∧
    (∀ (i : Edge Y) (j : Edge W), j.val = (if i.val ≤ xs.length then i.val else i.val+1) →
      eBal f (edgeEquiv W j) = eBal g (edgeEquiv Y i)) ∧
    (∀ (j : Edge W) (l : Fin (Y.steps.length+1)), j.val = xs.length+1 → l.val = j.val →
      eBal f (edgeEquiv W j) = bBal g l) ∧
    ConnectedGrading f ∧ Surp W f = Surp Y g ∧
    (∀ m, g ∈ G_h Y m → a+2 ≤ m → f ∈ G_h W m) := by
  have hb (k : Fin (W.steps.length+1)) (l : Fin (Y.steps.length+1))
      (h : l.val = (if k.val ≤ xs.length+1 then k.val else k.val-1)) :
      bBal f k = bBal g l := by
    rw [←gradedWord_boundary,←gradedWord_boundary,hY,hW,h]
    have he := insertion_prefix_balances a xs ys k.val
    unfold prefixBalance at he
    unfold KroneckerStack.credit
    split_ifs at he ⊢ <;> exact he
  have hn := connected_nodeRun hg
  rw [←gradedWord_trace,hY] at hn
  have hn' := node_insertion _ _ _ _ hy hn
  rw [←hW,gradedWord_trace] at hn'
  refine ⟨hb,?_,?_,nodeRun_connected hn',?_,?_⟩
  · intro i j h
    unfold eBal
    apply hb
    simp only [Equiv.symm_apply_apply]
    split_ifs at h ⊢ <;> omega
  · intro j l hj hl
    unfold eBal
    apply hb
    simp only [Equiv.symm_apply_apply]
    split <;> omega
  · have h₁ := nodeRun_balance hn'
    have h₂ := nodeRun_balance (connected_nodeRun hg)
    exact congrArg (fun z : ℤ => z-1) (h₁.trans h₂.symm)
  · intro m hm ha e
    have hw : ∀ z ∈ xs ++ ys, z.grade ≤ m := by
      intro z hz
      have h : z ∈ gradedWord Y g := hY.symm ▸ List.mem_cons_of_mem _ hz
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      split <;> exact hm _
    have hf := insertion_grade_bound m a xs ys ha hw
    rw [←hW] at hf
    obtain ⟨i,rfl⟩ := (edgeEquiv W).surjective e
    have h := hf _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    split at h <;> exact h

open KroneckerManuscriptRecolorMaps KroneckerColoring KroneckerRecolPaletteBridge KroneckerRecolShell
open KroneckerDeletionColoring KroneckerDeletionInteriorColors KroneckerLowerPalette
open KroneckerPathWordIndex KroneckerWordCounts KroneckerUnitPreservingLoopShell
open KroneckerStack (credit)

private theorem lower_credit (xs : List KroneckerStack.Edge) (i : ℕ) (hi : i < xs.length)
    (a b : ℕ) (h : xs[i] = .H a) :
    credit (xs.set i (.H b)) = credit xs := by
  have he : (xs.set i (.H b)).map KroneckerStack.Edge.credit =
      xs.map KroneckerStack.Edge.credit := by
    apply List.ext_getElem
    · simp
    · intro k hk hl
      by_cases hki : k = i
      · subst k
        simp [h,KroneckerStack.Edge.credit]
      · simp [Ne.symm hki]
  exact congrArg List.sum he

/-- Lemma 4.6(2a). No connectivity condition is imposed on the chosen output. -/
theorem deletion_surplus_every {m : ℕ} (U : TNEPath) (u v : ℕ) (hu : u+1 ≤ m)
    (hv : v-1 ≤ m) (hm : 2 ≤ m) (hpos : 1 ≤ v) (r : Edge U)
    (hr : U.steps[r.val] = false) (j : Fin r.val) (hx : U.steps[j.val]'(lt_trans j.isLt r.isLt) = true)
    (c : Coloring m U.steps.length) (hj : 0 < grade (c ⟨j.val, lt_trans j.isLt r.isLt⟩)) :
    Surp _ (KroneckerRecolorConstructions.deletion U u v hu hv hm hpos r j c).1 =
      Surp U (fromPalette U c).1 + (grade (c r) : ℤ) := by
  rw [KroneckerRecolDeletion.deletion_eq _ _ _ _ _ _ _ _ _ _ hj,
    surplus_credit,surplus_credit,gradedWord_fromPalette,gradedWord_fromPalette]
  change credit (pathWord (deletionPath u v U.steps r.val)
    (deletionColoring u v hu hv hm hpos U.steps r.val r.isLt j c)) - 1 = _
  rw [deletionColoring_word,editedColoring_word,hx]
  let w := pathWord U.steps c
  have hji : j.val < (w.take r.val).length := by simp [w,pathWord_length]
  have hh : (w.take r.val)[j.val] = .H (grade (c ⟨j.val,lt_trans j.isLt r.isLt⟩)) := by
    rw [List.getElem_take]
    unfold w
    rw [pathWord_getElem U.steps c j.val (lt_trans j.isLt r.isLt),hx]
    rfl
  have hl := lower_credit _ _ hji _ (grade (lowerPalette (c ⟨j.val,lt_trans j.isLt r.isLt⟩))) hh
  have hs := congrArg credit (pathWord_split_vertical U.steps c r.val r.isLt hr)
  unfold w at hl
  simp [credit,loopShell,paint,KroneckerStack.Edge.credit,List.sum_replicate] at hs hl ⊢
  omega

open KroneckerGeometricInsertionPrecursor KroneckerInsertionOccurrenceAssembly

private theorem insert_ofFn {α : Type} {n : ℕ} (u : Fin n → α) (b : α) (q : Fin (n+1)) :
    List.ofFn (q.insertNth b u) = (List.ofFn u).take q.val ++ b :: (List.ofFn u).drop q.val := by
  suffices ∀ (l : List α) (h : l.length = n), List.ofFn u = l →
      List.ofFn (q.insertNth b u) = l.take q.val ++ b :: l.drop q.val from
    this _ (List.length_ofFn) rfl
  intro l h he
  subst n
  have hu : u = l.get := by
    funext i
    have h' := congrArg (fun t : List α => t[i.val]?) he
    rw [List.getElem?_eq_getElem (by simp),List.getElem_ofFn,List.getElem?_eq_getElem i.isLt] at h'
    exact Option.some.inj h'
  rw [hu,ofFn_insertNth]

private theorem inserted_word {Y : TNEPath} (g : Grading Y)
    (r : KroneckerPredecessor.Horizontal (oldWord g)) (q : Fin (Y.steps.length+1)) :
    gradedWord _ (insertedGrading g r q) = List.ofFn (newWord g r q) := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  let j : Edge (insertedPath Y q) := ⟨i, by simpa only [gradedWord_length] using hi⟩
  let k := edgeIndexEquiv Y q (edgeEquiv _ j)
  have hk : k.val = i := by simp [k,KroneckerPaperPathGradings.edgeIndex,j]
  have hs : KroneckerPredecessor.IsHorizontal (newWord g r q) k ↔
      (insertedPath Y q).steps.get j = true := by
    rw [newWord_direction]
    unfold k
    rw [← inserted_step,Equiv.symm_apply_apply]
  simp only [gradedWord,List.getElem_ofFn]
  have he : (⟨i, by simpa only [List.length_ofFn] using hj⟩ : Fin (Y.steps.length+1)) = k :=
    Fin.ext hk.symm
  rw [he]
  change (if (insertedPath Y q).steps.get j then
    KroneckerStack.Edge.H (newWord g r q k).grade else .V (newWord g r q k).grade) = _
  cases ht : newWord g r q k with
  | H a =>
    have hh := hs.mp (by unfold KroneckerPredecessor.IsHorizontal; rw [ht]; trivial)
    exact ite_eq_left hh
  | V a =>
    have hv : (insertedPath Y q).steps.get j ≠ true := by
      intro he'
      have h := hs.mpr he'
      unfold KroneckerPredecessor.IsHorizontal at h
      rw [ht] at h
      exact h
    exact ite_eq_right hv

/-- Lemma 4.3 on the prescribed inserted path and grading. -/
theorem insertedGrading_balances {Y : TNEPath} (g : Grading Y) (hg : ConnectedGrading g)
    (r : KroneckerPredecessor.Horizontal (oldWord g)) (hr : r.val.val = 0)
    (q : Fin (Y.steps.length+1)) (hq : 0 < q.val) (hqn : q.val < Y.steps.length) :
    let f := insertedGrading g r q
    (∀ (k : Fin ((insertedPath Y q).steps.length+1)) (l : Fin (Y.steps.length+1)),
      l.val = (if k.val ≤ q.val then k.val else k.val-1) → bBal f k = bBal g l) ∧
    (∀ e, eBal f (copiedEdge Y q e) = eBal g e) ∧
    eBal f (addedEdge Y q) = bBal g q ∧
    ConnectedGrading f ∧ Surp _ f = Surp Y g ∧
    (∀ m, g ∈ G_h Y m → g (edgeEquiv Y r.val)+1 ≤ m → f ∈ G_h _ m) := by
  have hn := connected_nodeRun hg
  rw [←gradedWord_trace] at hn
  obtain ⟨a,rest,hw,_⟩ := hn
  have ho : List.ofFn (oldWord g) = .H (a+1) :: rest := hw
  have hroot : oldWord g r.val = .H (a+1) := by
    have h := congrArg (fun t : List KroneckerStack.Edge => t[r.val.val]?) ho
    rw [List.getElem?_eq_getElem (by simp)] at h
    rw [List.getElem_ofFn] at h
    change some (oldWord g r.val) = _ at h
    simpa [hr] using h
  have ha : g (edgeEquiv Y r.val) = a+1 := by
    exact (KroneckerPaperPathGradings.occurrenceWord_grade (bounded g) r.val).symm.trans
      (congrArg KroneckerStack.Edge.grade hroot)
  let u : Edge Y → KroneckerStack.Edge := fun i =>
    if i = r.val then .H ((oldWord g i).grade+1) else oldWord g i
  have hu : List.ofFn u = .H (a+2) :: rest := by
    have he : List.ofFn u = (List.ofFn (oldWord g)).set 0 (.H (a+2)) := by
      apply List.ext_getElem
      · simp
      intro i hi hj
      rw [List.getElem_ofFn]
      by_cases h : i = 0
      · subst i
        simp only [u, show (⟨0,by simpa using hi⟩ : Edge Y) = r.val from Fin.ext hr.symm,
          ite_true,hroot]
        simp [KroneckerStack.Edge.grade]
      · have hne : (⟨i,by simpa using hi⟩ : Edge Y) ≠ r.val :=
          fun e => h ((congrArg Fin.val e).trans hr)
        simp [u,hne,Ne.symm h]
    rw [he,ho]
    rfl
  have hu' : newWord g r q = q.insertNth (.V 0) u := by
    funext i
    induction i using Fin.succAboveCases q with
    | x => simp [newWord]
    | p i => simp [newWord,u]
  let xs := rest.take (q.val-1)
  let ys := rest.drop (q.val-1)
  have hl := congrArg List.length ho
  simp only [List.length_ofFn,List.length_cons] at hl
  have hx : xs.length+1 = q.val := by simp [xs]; omega
  have hy : ys ≠ [] := by
    intro h
    have h' := congrArg List.length h
    simp only [ys,List.length_drop,List.length_nil] at h'
    omega
  have hw' : gradedWord _ (insertedGrading g r q) = .H (a+2) :: (xs ++ .V 0 :: ys) := by
    rw [inserted_word,hu',insert_ofFn,hu]
    rw [show q.val = (q.val-1)+1 by omega]
    rfl
  have h := insertion g (insertedGrading g r q) hg a xs ys hy
    (by simpa only [xs,ys,List.take_append_drop] using hw) hw'
  rw [hx] at h
  refine ⟨h.1,?_,?_,h.2.2.2.1,h.2.2.2.2.1,?_⟩
  · intro e
    let i := (edgeEquiv Y).symm e
    let j := (edgeEquiv (insertedPath Y q)).symm (copiedEdge Y q e)
    have hj : j.val = (q.succAbove i).val :=
      congrArg Fin.val ((edgeIndexEquiv Y q).apply_symm_apply (q.succAbove i))
    have hh := h.2.1 i j (by
      rw [hj]
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp only [Fin.val_succ,Fin.val_castSucc] <;> omega)
    simpa only [i,j,Equiv.apply_symm_apply] using hh
  · let j := (edgeEquiv (insertedPath Y q)).symm (addedEdge Y q)
    have hj : j.val = q.val := congrArg Fin.val ((edgeIndexEquiv Y q).apply_symm_apply q)
    simpa only [j,Equiv.apply_symm_apply] using h.2.2.1 j q hj hj.symm
  · rw [ha]
    exact h.2.2.2.2.2

end KroneckerGeometricEditClaims
