import KroneckerWeistLocalizationDescent
import KroneckerWeistLocalizationPartition
import KroneckerRWEulerPrime

/-! A localization step including all grades hit by a lift. The extra
grades form a finite set and any omitted stable locus has Euler value zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WeistLocalization
open KroneckerPublishedModuli TorusLocalization KroneckerSupportDimensionPushforward
attribute [local instance] Classical.decEq Classical.propDecidable

variable {B D : Datum}

theorem Painting.Valid.up {P : Painting B D} (h : P.Valid)
    (w : D.A → ℤ) (i : Grade D w) : (P.up w i).Valid := by
  refine ⟨fun e => h.source e.val.1,fun e => h.target e.val.1,?_,?_,
    fun x => h.weight x.val.1,?_⟩
  · intro e f he
    have hs : (child D w i).source e = (child D w i).source f := congrArg Prod.fst he
    have ha : e.val.1 = f.val.1 :=
      h.hs (Prod.ext (congrArg (fun x : (child D w i).V => x.val.1) hs) (congrArg (fun z : (child D w i).V × B.A => z.2) he))
    exact Subtype.ext (Prod.ext ha (congrArg (fun x : (child D w i).V => x.val.2) hs))
  · intro e f he
    have ht : (child D w i).target e = (child D w i).target f := congrArg Prod.fst he
    have ha : e.val.1 = f.val.1 :=
      h.ht (Prod.ext (congrArg (fun x : (child D w i).V => x.val.1) ht) (congrArg (fun z : (child D w i).V × B.A => z.2) he))
    have hz : e.val.2 + w e.val.1 = f.val.2 + w f.val.1 :=
      congrArg (fun x : (child D w i).V => x.val.2) ht
    rw [ha] at hz
    exact Subtype.ext (Prod.ext ha (add_right_cancel hz))
  · have hh : (dim (child D w i)).mapDomain (fun x => x.val.1) = dim D :=
      (vector_push i.val Prod.fst).trans (Finsupp.ext i.property.2)
    have hk := congrArg (Finsupp.mapDomain P.side) hh
    rw [← Finsupp.mapDomain_comp] at hk
    exact hk.trans h.push

theorem chi_zero (D : Datum) (h : ¬Nonempty (canonical D)) : chi D = 0 := by
  let := not_nonempty_iff.mp h
  exact HasEuler.unique (canonical_hasEuler D) HasEuler.empty

abbrev StableGrade (D : Datum) (w : D.A → ℤ) :=
  @Index (quiv D) D.arrows w D.weight D.dimension

def forgetStable (D : Datum) (w : D.A → ℤ) (i : StableGrade D w) : Grade D w :=
  ⟨i.val,i.property.1,i.property.2.1⟩

theorem weighted_sum (D : Datum) (ha : Acyclic D) (hb : Balanced D) (hz : Nonzero D)
    (w : D.A → ℤ) (s : Finset (Grade D w))
    (hs : ∀ i : StableGrade D w, forgetStable D w i ∈ s) :
    chi D = ∑ i ∈ s, chi (child D w i) := by
  let : Fintype (quiv D).V := D.vertices
  let : Fintype (quiv D).A := D.arrows
  have he := weighted_localization (quiv D) w D.weight D.dimension ha hb hz
  refine he.trans ?_
  let t := Finset.univ.image (forgetStable D w)
  have ht : t ⊆ s := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact hs j
  have hadd : ∑ i ∈ t, chi (child D w i) = ∑ i ∈ s, chi (child D w i) := by
    apply Finset.sum_subset ht
    intro i _ h
    apply chi_zero
    intro hne
    let j : StableGrade D w := ⟨i.val,i.property.1,i.property.2,hne⟩
    exact h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  refine Eq.trans ?_ hadd
  unfold t
  rw [Finset.sum_image (by
    intro x _ y _ heq
    have heval := congrArg Subtype.val heq
    exact Subtype.ext heval)]
  rfl

def contribution (P : Painting B D) (q : Active B) : ℤ :=
  if Nonempty (Lift P q) then value q else 0

def Formula [Fintype (Active B)] (P : Painting B D) : Prop :=
  chi D = ∑ q : Active B, contribution P q

/-- The stable grades and those reached by a word lift suffice. A grade
of the second kind need not be known to support a stable quotient. -/
theorem step [Fintype (Active B)] (P : Painting B D) (hB : Nonzero B)
    (hu : ∀ q, Subsingleton (Lift P q)) (ha : Acyclic D) (hb : Balanced D) (hz : Nonzero D)
    (w : D.A → ℤ) (ih : ∀ i : Grade D w, Formula (P.up w i)) : Formula P := by
  let : Fintype (quiv D).A := D.arrows
  let R := {q : Active B // Nonempty (Lift P q)}
  have hex (q : R) : ∃! i : Grade D w, Nonempty (Lift (P.up w i) q.val) :=
    partition P w q.val (hu q.val) hB (Classical.choice q.property)
  let pick (q : R) := (hex q).exists.choose
  have hps (q : R) : Nonempty (Lift (P.up w (pick q)) q.val) := (hex q).exists.choose_spec
  let s := Finset.univ.image (forgetStable D w) ∪ Finset.univ.image pick
  have hs (i : StableGrade D w) : forgetStable D w i ∈ s :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  unfold Formula
  rw [weighted_sum D ha hb hz w s hs]
  have he : ∑ i ∈ s, chi (child D w i) =
      ∑ i ∈ s, ∑ q : Active B, contribution (P.up w i) q :=
    Finset.sum_congr rfl (fun i _ => ih i)
  rw [he, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : Nonempty (Lift P q)
  · let r : R := ⟨q,hq⟩
    have hr : pick r ∈ s :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
    rw [Finset.sum_eq_single_of_mem (pick r) hr]
    · exact (ite_eq_left (show Nonempty (Lift (P.up w (pick r)) q) from hps r)).trans
        (ite_eq_left hq).symm
    · intro j _ hj
      exact ite_eq_right (fun hj' => hj ((hex r).unique hj' (hps r)))
  · rw [contribution,ite_eq_right hq]
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun h => hq (Nonempty.map Lift.down h))

end WeistLocalization
