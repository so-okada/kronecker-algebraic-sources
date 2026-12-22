import KroneckerGeometricNodeClaims

/-!
# Restriction of a grading to a subpath

Manuscript references include Lemma 2.18.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerPredecessor

theorem closed_transport {n : ℕ} {U : Word n} {p : Fin n → Fin n} {x v : Fin n}
    (h : ClosedInterval U p x v) (hp : ValidThrough U p n)
    {m : ℕ} (hm : m = restrictionLength x v) (V : Word m)
    (ι : Fin m → Fin n) (hi : ∀ i, (ι i).val = x.val + i.val)
    (hV : ∀ i, V i = U (ι i)) :
    ∃ q, ValidThrough V q m ∧ (∀ i, IsHorizontal V i → q i = i) ∧
      (∀ i, ¬ IsHorizontal V i → ι (q i) = p (ι i)) ∧
      (∀ k ≤ m, ∀ i, load V q k i = load U p (x.val+k) (ι i)) ∧
      (∀ i j, IsNode V q i j ↔ IsNode U p (ι i) (ι j)) ∧
      (OwnedBalance U p → OwnedBalance V q) := by
  subst m
  have he : ι = restrictionEmbed x v := funext fun i => Fin.ext (hi i)
  subst ι
  have hw : V = restrictionWord U x v := funext hV
  subst V
  exact ⟨closedMap h hp,closed_valid h hp,fun i hi => dite_eq_left hi,
    closedMap_embed h hp,fun _ hk => closed_load h hp hk,
    closed_node_iff h hp, closed_ownedBalance h hp⟩

end KroneckerPredecessor

namespace KroneckerNaturalPathGradings
open KroneckerPaperPaths
open KroneckerPaperPathGradings (Horizontal Vertical edgeIndex)
variable {P : TNEPath} (g : Grading P) (p : Vertical P → Horizontal P)

/-- The endpoints are the first and last occurrences. The cut is [x.val,v.val+1]. -/
theorem closed_subpath (hp : IsHPrecursor g p) (x v : Edge P) (hxv : x.val ≤ v.val)
    (h : ∀ w : Vertical P, x.val ≤ edgeIndex w.val → edgeIndex w.val ≤ v.val →
      x.val ≤ edgeIndex (p w).val) :
    let X := subpath P x.val (v.val+1)
    let f := restrictGrading g x.val (v.val+1) v.isLt
    let ι := subpathEdge P x.val (v.val+1) v.isLt
    ∃ q, IsHPrecursor f q ∧
      (∀ w : Vertical X, ι ((edgeEquiv X).symm (q w).val) =
        ownerIndex g p (ι ((edgeEquiv X).symm w.val))) ∧
      (∀ k ≤ X.steps.length, ∀ y : Horizontal X,
        KroneckerPaperPathGradings.assignmentCount q k y =
          KroneckerPredecessor.load (occurrenceWord g) (ownerIndex g p) (x.val+k)
            (ι ((edgeEquiv X).symm y.val))) ∧
      (∀ (y : Horizontal X) (w : Vertical X), IsNode f q y w ↔
        KroneckerPredecessor.IsNode (occurrenceWord g) (ownerIndex g p)
          (ι ((edgeEquiv X).symm y.val)) (ι ((edgeEquiv X).symm w.val))) ∧
      (NodeBalance g p → NodeBalance f q) ∧
      (∀ i : Edge X, eBal f (edgeEquiv X i) = eBal g (edgeEquiv P (ι i)) -
        bBal g ⟨x.val,Nat.lt_succ_of_lt x.isLt⟩) := by
  let X := subpath P x.val (v.val+1)
  let f := restrictGrading g x.val (v.val+1) v.isLt
  let ι := subpathEdge P x.val (v.val+1) v.isLt
  have hc : KroneckerPredecessor.ClosedInterval (occurrenceWord g) (ownerIndex g p) x v := by
    intro i hi hv
    obtain ⟨hl,hu⟩ := KroneckerPredecessor.mem_nodeOccurrences.mp hi
    obtain ⟨w,hw⟩ := (KroneckerPaperPathGradings.verticalEquiv (bounded g)).surjective ⟨i,hv⟩
    have he : (edgeEquiv P).symm w.val = i := congrArg Subtype.val hw
    rw [←he,owner_edge g p]
    apply h w <;> unfold edgeIndex <;> rw [he] <;> assumption
  have hl : X.steps.length = v.val+1-x.val :=
    subpath_length P (by omega) v.isLt
  obtain ⟨r,hr,hh,he,hc',hn,hb⟩ := KroneckerPredecessor.closed_transport hc
    (owner_valid g p hp) (m:=X.steps.length) hl (occurrenceWord f) ι (fun _ => rfl)
    (KroneckerPaperPathGradings.restrictGrading_occurrence (bounded g) x.val _ v.isLt)
  obtain ⟨q,hq⟩ := (hPrecursor_exists_iff f).mpr
    (KroneckerPredecessor.valid_implies_prefix_inequalities _ r hr)
  have hqr : ownerIndex f q = r := by
    funext i
    by_cases hi : KroneckerPredecessor.IsHorizontal (occurrenceWord f) i
    · exact (show ownerIndex f q i = i from dite_eq_left hi).trans (hh i hi).symm
    · exact KroneckerPredecessor.valid_unique _ _ _ (owner_valid f q hq) hr i i.isLt hi
  subst r
  refine ⟨q,hq,?_,?_,?_,hb,?_⟩
  · intro w
    rw [←owner_edge f q]
    exact he _ (KroneckerPaperPathGradings.verticalEquiv (bounded f) w).property
  · intro k hk y
    rw [←prefix_load f q]
    exact hc' k hk _
  · intro y w
    exact (node_indices f q y w).trans (hn _ _)
  · intro i
    simp only [eBal,Equiv.symm_apply_apply]
    have hi : i.val+1 ≤ v.val+1-x.val := hl ▸ i.isLt
    have heq := restrictGrading_bBal g x.val (v.val+1) (by omega) v.isLt (i.val+1) hi
    exact heq
end KroneckerNaturalPathGradings
