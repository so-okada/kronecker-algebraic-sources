import KroneckerManuscriptClaimSpecializations

/-!
# Shell paths and their gradings

Manuscript references include Lemma 3.8.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
namespace KroneckerShellTraceClaims
open KroneckerNaturalPathGradings KroneckerPaperPaths KroneckerPaperTraceBridge
open KroneckerBalanceTraceCorrespondence KroneckerShellBoundaryClaims
open KroneckerManuscriptShell KroneckerExplicitShellCorrespondence
open KroneckerPaperPathGradings (Horizontal Vertical edgeIndex)
open KroneckerPaperConnected (wordList connected_nodeRun nodeRun_connected)

structure Child where
  X : TNEPath
  f : Grading X
  connected : ConnectedGrading f

def Child.encode (z : Child) := (gradedWord z.X z.f, (Surp z.X z.f).toNat)

theorem children_nodes (xs : List Child) :
    ∀ w ∈ xs.map Child.encode, KroneckerStack.NodeRun w.1 w.2 := by
  intro w hw
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
  change KroneckerStack.NodeRun (gradedWord z.X z.f) _
  rw [gradedWord_trace]
  exact connected_nodeRun z.connected

/-- Definition 3.1. The boundary after the initial run and the first i input paths. -/
def ShellBdry (u : ℕ) (xs : List Child) (i : ℕ) :=
  u+1 + ((xs.take i).map (fun z => z.X.steps.length)).sum

private theorem length_children (xs : List Child) :
    ((xs.map Child.encode).flatMap Prod.fst).length =
      (xs.map (fun z => z.X.steps.length)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.flatMap_cons,List.length_append,ih]
    simp [Child.encode]

theorem shell_index (xs : List Child) (u i : ℕ) :
    boundaryIndex u (xs.map Child.encode) i = ShellBdry u xs i := by
  rw [boundaryIndex,←List.map_take,length_children]
  rfl

private theorem surplus_children (xs : List Child) :
    ((((xs.map Child.encode).map Prod.snd).sum : ℕ) : ℤ) =
      (xs.map (fun z => Surp z.X z.f)).sum := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    have h := KroneckerPaperConnected.nodeRun_balance (connected_nodeRun z.connected)
    have hpos : 0 ≤ Surp z.X z.f := by
      change 0 ≤ KroneckerCompatibility.balance (geometricTrace z.f) z.X.steps.length - 1
      omega
    rw [List.map_cons,List.map_cons,List.sum_cons,Nat.cast_add,ih,List.map_cons,List.sum_cons]
    exact congrArg₂ (· + ·) (Int.toNat_of_nonneg hpos) rfl

variable {X : TNEPath} (f : Grading X) (u v ε : ℕ)

/-- Lemma 3.8(2,3). The input equation expresses concatenation in order. -/
theorem shell_debts_balances (xs : List Child) (hv : 1 ≤ v)
    (hX : gradedWord X f = (xs.map Child.encode).flatMap Prod.fst)
    (he : (ε:ℤ) ≤ (xs.map (fun z => Surp z.X z.f)).sum) :
    let g := GShell X f u v xs.length ε
    ∃ p, IsHPrecursor g p ∧ ∀ i ≤ xs.length,
      ∃ hr : ShellBdry u xs i ≤ (path X u v).steps.length,
      (∀ x : Horizontal (path X u v), edgeIndex x.val < ShellBdry u xs i →
        Debt g p x (ShellBdry u xs i) = if edgeIndex x.val = 0 then 1 else 0) ∧
      bBal g ⟨ShellBdry u xs i,Nat.lt_succ_of_le hr⟩ =
        1 + (i:ℤ) + ((xs.take i).map (fun z => Surp z.X z.f)).sum := by
  let g := GShell X f u v xs.length ε
  let Y := path X u v
  let ws := xs.map Child.encode
  have hw : wordList (geometricTrace g) Y.steps.length = Shell ws u v ε := by
    rw [←gradedWord_trace]
    simpa only [List.length_map] using shell_encoding X f u v ε hv _ hX
  have he' : ε ≤ (ws.map Prod.snd).sum := by
    rw [←surplus_children] at he
    exact_mod_cast he
  have hg : ConnectedGrading g := by
    apply nodeRun_connected (c := (ws.map Prod.snd).sum-ε)
    rw [hw]
    exact KroneckerStack.shell_node u (v-1) ε ws (children_nodes xs) he'
  obtain ⟨p,hp⟩ := connected_precursor g hg
  refine ⟨p,hp,fun i hi => ?_⟩
  have hr := (shell_prefix u v ε ws hw i).1
  obtain ⟨hd,hb⟩ := shell_boundary_claims u v ε ws (children_nodes xs) he' hw
    (geometricPrecursor g p) (geometricPrecursor_valid g p hp) i (by simpa [ws] using hi)
  unfold ws at hr hd hb
  rw [shell_index] at hr hd hb
  refine ⟨hr.le,?_,?_⟩
  · intro x hx
    let k := (edgeEquiv Y).symm x.val
    have hk : Y.steps.get k = true := x.property
    have heq : horizontalAt k hk = x := Subtype.ext ((edgeEquiv Y).apply_symm_apply _)
    have h := hd ⟨k,(geometric_horizontal_iff g k).mpr hk⟩ hx
    rw [geometric_occurrence_debt g p hp _ hr.le k hk,heq] at h
    have hn := debt_nonnegative g p hp x _ hr.le
    change (Debt g p x _).toNat = (if edgeIndex x.val = 0 then 1 else 0) at h
    change Debt g p x _ = _
    split_ifs at h ⊢ <;> omega
  · rw [←List.map_take,surplus_children] at hb
    exact hb

/-- Lemma 3.8(1), for the factor immediately after any list of earlier factors.
The index equalities express both applications of the shell inclusion. -/
theorem shell_precursor (pre post : List Child) (z : Child) (hv : 1 ≤ v)
    (hX : gradedWord X f = ((pre ++ z :: post).map Child.encode).flatMap Prod.fst) :
    let g := GShell X f u v (pre ++ z :: post).length ε
    let r := ShellBdry u pre pre.length
    ∀ p q, IsHPrecursor z.f p → IsHPrecursor g q →
    ∀ w : Vertical z.X, ∃ t : Vertical (path X u v),
      edgeIndex t.val = r + edgeIndex w.val ∧
      edgeIndex (q t).val = r + edgeIndex (p w).val := by
  let g := GShell X f u v (pre ++ z :: post).length ε
  let Y := path X u v
  let a := [(.H (u+1) : KroneckerStack.Edge)] ++ List.replicate u (.V 0) ++
    (pre.map Child.encode).flatMap Prod.fst
  let b := (post.map Child.encode).flatMap Prod.fst ++ [.H (v-1)] ++
    List.replicate (v-1) (.V 0) ++ [.V ((pre ++ z :: post).length+1+ε)]
  have hw : wordList (geometricTrace g) Y.steps.length =
      a ++ (wordList (geometricTrace z.f) z.X.steps.length ++ b) := by
    rw [←gradedWord_trace,←gradedWord_trace,gradedWord_shell _ _ _ _ _ _ hv,hX]
    simp [a,b,Child.encode,List.append_assoc]
  have ha : a.length = ShellBdry u pre pre.length := by
    simp only [a,List.length_append,List.length_singleton,List.length_replicate,
      length_children,ShellBdry,List.take_length]
    omega
  have hl := congrArg List.length hw
  simp only [wordList,List.length_map,List.length_range',List.length_append] at hl
  dsimp only
  intro p q hp hq w
  let k := (edgeEquiv z.X).symm w.val
  let l : Edge Y := ⟨a.length + k.val,by omega⟩
  have hcopy := trace_copy_at a b hw
  have hn : ¬ KroneckerPredecessor.IsHorizontal (sample (geometricTrace z.f) z.X.steps.length) k :=
    fun h => (by decide : true ≠ false) (((geometric_horizontal_iff z.f k).mp h).symm.trans w.property)
  have ht : Y.steps.get l = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have h' := (geometric_horizontal_iff g l).mpr h
    unfold KroneckerPredecessor.IsHorizontal sample at h' hn
    change (match geometricTrace g (a.length + k.val) with
      | .H _ => True | .V _ => False) at h'
    rw [hcopy k.val k.isLt] at h'
    exact hn h'
  let t : Vertical Y := ⟨edgeEquiv Y l,by simpa using ht⟩
  have heq : (edgeEquiv Y).symm t.val = l := (edgeEquiv Y).symm_apply_apply l
  refine ⟨t,?_,?_⟩
  · unfold edgeIndex
    rw [heq,←ha]
  · have hm := copied_precursor (r:=a.length)
      (KroneckerPredecessor.extend _ (geometricPrecursor z.f p))
      (KroneckerPredecessor.extend _ (geometricPrecursor g q))
      (geometricPrecursor_valid z.f p hp) (geometricPrecursor_valid g q hq)
      (by change a.length + z.X.steps.length ≤ Y.steps.length; omega) hcopy k hn
    rw [←precursor_index g q t,←precursor_index z.f p w,heq,←ha]
    exact hm
end KroneckerShellTraceClaims
