import KroneckerGeometricWitnessClaims
import KroneckerClosedIntervalHelpers

/-!
# Node identities for path gradings

Manuscript references include Lemma 2.17, Lemma 2.19, Lemma 2.25.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerNaturalPathGradings
open KroneckerPaperPaths KroneckerPrecursorPrefixHelpers
open KroneckerPaperPathGradings (Horizontal Vertical edgeIndex assignmentCount)
variable {P : TNEPath} (g : Grading P) (p : Vertical P → Horizontal P)
  (hp : IsHPrecursor g p)

theorem prefix_load (x : Horizontal P) (k : ℕ) :
    KroneckerPredecessor.load (occurrenceWord g) (ownerIndex g p) k ((edgeEquiv P).symm x.val) =
      assignmentCount p k x :=
  (KroneckerPaperPathGradings.assignmentCount_occurrences (bounded g) p k x).symm

theorem owner_edge (v : Vertical P) : ownerIndex g p ((edgeEquiv P).symm v.val) = (edgeEquiv P).symm (p v).val := by
  let w := KroneckerPaperPathGradings.verticalEquiv (bounded g) v
  change KroneckerPredecessor.extend _ _ w.val = _
  rw [KroneckerPredecessor.extend_vertical]
  simp only [w,KroneckerPaperPathGradings.predecessorOccurrences,Equiv.symm_apply_apply]
  rfl

private theorem grade_at (x : Horizontal P) : (occurrenceWord g ((edgeEquiv P).symm x.val)).grade = g x.val := by
  have h := KroneckerPaperPathGradings.occurrenceWord_grade (bounded g) ((edgeEquiv P).symm x.val)
  rw [Equiv.apply_symm_apply] at h
  exact h

include hp
theorem assignment_prefix (x : Horizontal P) {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ P.steps.length) :
    assignmentCount p 0 x = 0 ∧ assignmentCount p k x ≤ assignmentCount p l x ∧
    assignmentCount p l x ≤ g x.val ∧
    (assignmentCount p k x = g x.val → assignmentCount p l x = g x.val ∧
      ∀ v : Vertical P, p v = x → edgeIndex v.val < k) := by
  have h := prefix_counts (owner_valid g p hp) hkl hl ((edgeEquiv P).symm x.val)
  rw [prefix_load,prefix_load,prefix_load,grade_at] at h
  refine ⟨h.1,h.2.1,h.2.2,fun he => ⟨by omega,?_⟩⟩
  intro v hv
  subst x
  by_contra hn
  have hV := (KroneckerPaperPathGradings.verticalEquiv (bounded g) v).property
  have ht := before_assigned (owner_valid g p hp) (v:=(edgeEquiv P).symm v.val) hV
    (owner_edge g p v) (le_of_not_gt hn)
  rw [prefix_load,grade_at] at ht
  omega

theorem assignment_between (v w : Vertical P) (hl : edgeIndex (p v).val < edgeIndex w.val)
    (hu : edgeIndex w.val ≤ edgeIndex v.val) :
    edgeIndex (p v).val ≤ edgeIndex (p w).val ∧ edgeIndex (p w).val < edgeIndex w.val := by
  have h := assignments_between (owner_valid g p hp) (v:=(edgeEquiv P).symm v.val) (w:=(edgeEquiv P).symm w.val)
    (KroneckerPaperPathGradings.verticalEquiv (bounded g) v).property (owner_edge g p v) hl hu
    (KroneckerPaperPathGradings.verticalEquiv (bounded g) w).property
  rw [owner_edge] at h
  exact h.2

theorem node_inside (x y : Horizontal P) (v : Vertical P) (hn : IsNode g p x v)
    (hl : edgeIndex x.val < edgeIndex y.val) (hu : edgeIndex y.val ≤ edgeIndex v.val)
    (hpos : 0 < g y.val) :
    ∃ w : Vertical P, IsNode g p y w ∧ edgeIndex w.val < edgeIndex v.val := by
  have h := (node_indices g p x v).mp hn
  obtain ⟨z,hz,hlt⟩ := h.interior_node (owner_valid g p hp) (y:=(edgeEquiv P).symm y.val)
    (KroneckerPaperPathGradings.horizontalEquiv (bounded g) y).property hl hu
    (by rw [grade_at]; exact hpos)
  obtain ⟨w,hw⟩ := (KroneckerPaperPathGradings.verticalEquiv (bounded g)).surjective
    ⟨z,hz.end_vertical⟩
  have he : (edgeEquiv P).symm w.val = z := congrArg Subtype.val hw
  refine ⟨w,(node_indices g p y w).mpr ?_,?_⟩
  · rw [he]; exact hz
  · unfold edgeIndex; rw [he]; exact hlt

theorem node_balances_geometric (hb : NodeBalance g p)
    (x : Horizontal P) (v : Vertical P) (hn : IsNode g p x v) :
    (∀ i : Fin (P.steps.length+1), edgeIndex x.val + 1 ≤ i.val →
      i.val ≤ edgeIndex v.val + 1 → eBal g x.val ≤ bBal g i) ∧
    (∀ y : Horizontal P, edgeIndex x.val < edgeIndex y.val →
      edgeIndex y.val ≤ edgeIndex v.val → eBal g x.val < eBal g y.val) := by
  have h := (node_indices g p x v).mp hn
  have he : occurrenceWord g = KroneckerPaperTraceBridge.sample (geometricTrace g)
      P.steps.length := KroneckerBalanceTraceCorrespondence.geometricWord_eq g
  have hb' : KroneckerPredecessor.OwnedBalance (occurrenceWord g) (ownerIndex g p) := hb
  constructor
  · intro i hi hj
    have hi' := h.balance_lower_bound (i:=i.val) (owner_valid g p hp) hb' hi hj
    rw [KroneckerPredecessor.baseline,he,
      KroneckerPaperConnected.finite_balance_eq ((edgeEquiv P).symm x.val).isLt,
      KroneckerPaperConnected.finite_balance_eq (Nat.le_of_lt_succ i.isLt)] at hi'
    exact hi'
  · intro y hy hz
    have hi' := h.interior_baseline_lt (y:=(edgeEquiv P).symm y.val) (owner_valid g p hp) hb'
      (KroneckerPaperPathGradings.horizontalEquiv (bounded g) y).property hy hz
    unfold KroneckerPredecessor.baseline at hi'
    rw [he,KroneckerPaperConnected.finite_balance_eq ((edgeEquiv P).symm x.val).isLt,
      KroneckerPaperConnected.finite_balance_eq ((edgeEquiv P).symm y.val).isLt] at hi'
    exact hi'

theorem node_debt_identity (x : Horizontal P) (v : Vertical P) (hn : IsNode g p x v)
    (j : Edge P) (hj : edgeIndex x.val ≤ j.val) (hk : j.val ≤ edgeIndex v.val) :
    NGrDiff g x.val (edgeEquiv P j) =
      -(∑ i ∈ KroneckerShadowDebtHelpers.horizontalInterval (occurrenceWord g) (edgeIndex x.val)
        (j.val+1), if h : P.steps.get i = true then
          Debt g p (KroneckerBalanceTraceCorrespondence.horizontalAt i h) (j.val+1) else 0) := by
  have hd := KroneckerShadowDebtHelpers.node_debt_sum ((node_indices g p x v).mp hn)
    (owner_valid g p hp) (Nat.succ_le_succ hk)
  have hi := NGrDiff_interval g ((edgeEquiv P).symm x.val) j hj
  rw [Equiv.apply_symm_apply] at hi
  rw [hi,hd]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i h
  have hi := (KroneckerPaperPathGradings.occurrenceWord_horizontal (bounded g) i).mp
    (Finset.mem_filter.mp h).2
  rw [dite_eq_left hi]
  let y := KroneckerBalanceTraceCorrespondence.horizontalAt i hi
  have he : (edgeEquiv P).symm y.val = i := (edgeEquiv P).symm_apply_apply i
  have ha := prefix_load g p y (j.val+1)
  have hg := grade_at g y
  rw [he] at ha hg
  rw [ha,hg]
  rfl

/-- Lemma 2.17, Claims 2(a)–2(c). The index of v is the number of preceding edges. -/
theorem assigned_prefix_bounds (v : Vertical P) (k : ℕ) (hk : k ≤ edgeIndex v.val) :
    edgeIndex (p v).val < edgeIndex v.val ∧
    assignmentCount p k (p v) ≤ assignmentCount p (edgeIndex v.val) (p v) ∧
    assignmentCount p (edgeIndex v.val) (p v) ≤ g (p v).val - 1 ∧
    1 ≤ Debt g p (p v) k := by
  have h := before_assigned (owner_valid g p hp) (v:=(edgeEquiv P).symm v.val)
    (KroneckerPaperPathGradings.verticalEquiv (bounded g) v).property (owner_edge g p v)
    (le_refl (edgeIndex v.val))
  rw [prefix_load,grade_at] at h
  have hm := (assignment_prefix g p hp (p v) hk
    (Nat.le_of_lt ((edgeEquiv P).symm v.val).isLt)).2.1
  refine ⟨h.1,hm,?_⟩
  unfold Debt
  unfold edgeIndex at *
  omega

/-- Lemma 2.17(3). Saturation, interval containment and the greatest assigned edge. -/
theorem interior_prefix_node (v : Vertical P) (y : Horizontal P)
    (hl : edgeIndex (p v).val < edgeIndex y.val) (hu : edgeIndex y.val < edgeIndex v.val) :
    assignmentCount p (edgeIndex v.val) y = g y.val ∧
    assignmentCount p P.steps.length y = g y.val ∧
    (∀ w : Vertical P, p w = y → edgeIndex y.val < edgeIndex w.val ∧
      edgeIndex w.val < edgeIndex v.val) ∧
    (0 < g y.val → ∃ w : Vertical P, IsNode g p y w ∧
      IsGreatest {k | ∃ z : Vertical P, p z = y ∧ edgeIndex z.val = k} (edgeIndex w.val) ∧
      edgeIndex y.val < edgeIndex w.val ∧ edgeIndex w.val < edgeIndex v.val) := by
  have hv := (KroneckerPaperPathGradings.verticalEquiv (bounded g) v).property
  have hy := (KroneckerPaperPathGradings.horizontalEquiv (bounded g) y).property
  have h := interior_saturated (owner_valid g p hp) (v:=(edgeEquiv P).symm v.val)
    (y:=(edgeEquiv P).symm y.val) hv (owner_edge g p v) hy hl hu
  rw [prefix_load,prefix_load,grade_at] at h
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro w hw
    apply h.2.2 ((edgeEquiv P).symm w.val)
    exact KroneckerPredecessor.mem_assignedEdges.mpr
      ⟨(KroneckerPaperPathGradings.verticalEquiv (bounded g) w).property,by rw [owner_edge,hw]⟩
  · intro hg
    obtain ⟨hF,hn,ha,hb⟩ := interior_max_node (owner_valid g p hp) (v:=(edgeEquiv P).symm v.val)
      (y:=(edgeEquiv P).symm y.val) hv (owner_edge g p v) hy hl hu (by rw [grade_at]; exact hg)
    obtain ⟨w,hw⟩ := (KroneckerPaperPathGradings.verticalEquiv (bounded g)).surjective
      ⟨_,hn.end_vertical⟩
    have he : (edgeEquiv P).symm w.val = Finset.max' _ hF := congrArg Subtype.val hw
    have hn' := (node_indices g p y w).mpr (by rw [he]; exact hn)
    refine ⟨w,hn',⟨⟨w,hn'.1,rfl⟩,?_⟩,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact hn'.2.2 z hz
    · unfold edgeIndex
      rw [he]
      exact ⟨ha,hb⟩

end KroneckerNaturalPathGradings
