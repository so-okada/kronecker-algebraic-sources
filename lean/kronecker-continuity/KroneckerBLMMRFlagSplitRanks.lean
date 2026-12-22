import KroneckerBLMMRFlagSplitModel
import KroneckerBLMMRFlagWallFactors

/-!
# Jump labels in coordinates adapted to a subobject

On each arm the counts of labels through each cut determine the labels.
In adapted coordinates the induced step on a product of subspaces is
the product of the two induced steps. Thus embedding a subspace of the
subobject preserves its jumps, while pulling back a quotient subspace
adds all jumps of the subobject.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

private def armCount (A : Finset Label) (t : Bool) (k : ℕ) : ℕ :=
  ((part t A).filter (fun i => i.2 ≤ k)).card

private theorem mem_iff_gain (A : Finset Label) (t : Bool) (k : ℕ) :
    (t,k) ∈ A ↔ ((part t A).filter (fun i => i.2 < k)).card < armCount A t k := by
  unfold armCount
  constructor
  · intro h
    apply Finset.card_lt_card
    constructor
    · intro i hi
      obtain ⟨ha,hk⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨ha,hk.le⟩
    · intro hs
      have hm : (t,k) ∈ (part t A).filter (fun i => i.2 ≤ k) := by
        simp [part, h]
      exact lt_irrefl k (Finset.mem_filter.mp (hs hm)).2
  · intro h
    by_contra hn
    apply not_le_of_gt h
    apply Finset.card_le_card
    intro i hi
    obtain ⟨ha,hk⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨ha,lt_of_le_of_ne hk ?_⟩
    intro he
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp ha
    exact hn ((show i = (t,k) from Prod.ext ht he) ▸ hm)

private theorem eq_of_armCount {A B : Finset Label}
    (h : ∀ t k, armCount A t k = armCount B t k) : A = B := by
  ext i
  obtain ⟨t,k⟩ := i
  have hb : ((part t A).filter (fun i => i.2 < k)).card =
      ((part t B).filter (fun i => i.2 < k)).card := by
    cases k with
    | zero => simp
    | succ k => simpa only [Nat.lt_succ_iff, armCount] using h t k
  rw [mem_iff_gain, mem_iff_gain, hb, h]

private theorem armCount_union {A B : Finset Label} (hd : Disjoint A B)
    (t : Bool) (k : ℕ) :
    armCount (A ∪ B) t k = armCount A t k + armCount B t k := by
  let cut (X : Finset Label) := (part t X).filter (fun i => i.2 ≤ k)
  have hu : cut (A ∪ B) = cut A ∪ cut B := by
    ext i
    simp only [cut, part, Finset.mem_filter, Finset.mem_union]
    tauto
  have hd' : Disjoint (cut A) (cut B) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
  exact (congrArg Finset.card hu).trans (Finset.card_union_of_disjoint hd')

variable {R S T : Finset Label} {U : Spaces R}

private theorem armCount_jumps (V : Spaces R) (t : Bool) (k : ℕ) :
    armCount (jumps V) t k = finrank ℂ (V t ⊓ stepSpace R t k : Submodule ℂ (Fibre R t)) := by
  rw [armCount, part_jumps, jumpSet_step]

namespace Adapted
variable (d : Adapted R S T U)

private theorem prod_step_rank (V : Spaces S) (W : Spaces T) (t : Bool) (k : ℕ) :
    finrank ℂ (((V t).prod (W t)).comap (d.e t).toLinearMap ⊓ stepSpace R t k :
      Submodule ℂ (Fibre R t)) =
    finrank ℂ (V t ⊓ stepSpace S t k : Submodule ℂ (Fibre S t)) +
    finrank ℂ (W t ⊓ stepSpace T t k : Submodule ℂ (Fibre T t)) := by
  let P := V t ⊓ stepSpace S t k
  let Q := W t ⊓ stepSpace T t k
  have hp : ((V t).prod (W t)).comap (d.e t).toLinearMap ⊓ stepSpace R t k =
      (P.prod Q).comap (d.e t).toLinearMap := by
    ext x
    change (((d.e t x).1 ∈ V t ∧ (d.e t x).2 ∈ W t) ∧ x ∈ stepSpace R t k) ↔
      (((d.e t x).1 ∈ V t ∧ (d.e t x).1 ∈ stepSpace S t k) ∧
        ((d.e t x).2 ∈ W t ∧ (d.e t x).2 ∈ stepSpace T t k))
    rw [d.step t k x]
    tauto
  have hr := (d.e t).finrank_map_eq ((P.prod Q).comap (d.e t).toLinearMap)
  rw [Submodule.map_comap_eq_of_surjective (f := (d.e t).toLinearMap) (d.e t).surjective] at hr
  let e : ↥(P.prod Q) ≃ₗ[ℂ] (↥P × ↥Q) :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun y => ⟨(y.1.val, y.2.val), ⟨y.1.property, y.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [hp]
  exact hr.symm.trans (e.finrank_eq.trans Module.finrank_prod)

theorem jumps_lower (V : Spaces T) : jumps (d.lower V) = jumps V := by
  apply eq_of_armCount
  intro t k
  rw [armCount_jumps, armCount_jumps]
  have h := d.prod_step_rank (⊥ : Spaces S) V t k
  have hz : finrank ℂ ((⊥ : Spaces S) t ⊓ stepSpace S t k : Submodule ℂ (Fibre S t)) = 0 :=
    Submodule.finrank_eq_zero.mpr (inf_eq_left.mpr bot_le)
  rw [hz, zero_add] at h
  exact h

theorem jumps_upper (hd : Disjoint S T) (he : S ∪ T = R) (V : Spaces S) :
    jumps (d.upper V) = jumps V ∪ T := by
  subst R
  have hv : Disjoint (jumps V) T :=
    Finset.disjoint_left.mpr (fun _ hi hj => Finset.disjoint_left.mp hd (jumps_subset V hi) hj)
  apply eq_of_armCount
  intro t k
  have ht := armCount_jumps (⊤ : Spaces T) t k
  rw [jumps_top] at ht
  rw [armCount_union hv, armCount_jumps, armCount_jumps, ht]
  exact d.prod_step_rank V (⊤ : Spaces T) t k

end Adapted
end BLMMRPrimitive.Flags
