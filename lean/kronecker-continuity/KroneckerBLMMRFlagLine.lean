import KroneckerBLMMRFlagJumpSet

/-!
# Jump sets of the zero space, the whole space and coordinate lines

A subspace lies in a flag step exactly when all its jumps occur by that step.
For a coordinate line the least such step determines its unique jump.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

theorem jumpSet_bot (t : Bool) (S : Finset Label) : jumpSet t S ⊥ = ∅ := by
  apply Finset.card_eq_zero.mp
  rw [jumpSet_card]
  simp

theorem jumpSet_top (t : Bool) (S : Finset Label) : jumpSet t S ⊤ = part t S := by
  apply Finset.eq_of_subset_of_card_le (jumpSet_subset t S ⊤)
  rw [jumpSet_card]
  simp [Fibre]

theorem jumpSet_le_iff (t : Bool) (S : Finset Label) (U : Submodule ℂ (Fibre S t)) (n : ℕ) :
    (∀ p ∈ jumpSet t S U, p.2 ≤ n) ↔ U ≤ stepSpace S t n := by
  rw [← Finset.card_filter_eq_iff (p := fun p : Label => p.2 ≤ n), jumpSet_step, jumpSet_card]
  constructor
  · intro h
    exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left h)
  · intro h
    rw [inf_eq_left.mpr h]

theorem exists_line_jump (t : Bool) (S : Finset Label) (i : Label) (hi : i ∈ part t S) :
    ∃ U : Submodule ℂ (Fibre S t), jumpSet t S U = {i} := by
  let j : ↥(part t S) := ⟨i,hi⟩
  let e : Fibre S t := fun k => if k = j then 1 else 0
  have ej : e j = 1 := by simp [e]
  have hn : e ≠ 0 := by
    intro he
    rw [he, Pi.zero_apply] at ej
    exact zero_ne_one ej
  let U := Submodule.span ℂ ({e} : Set (Fibre S t))
  have hu : finrank ℂ U = 1 := finrank_span_singleton hn
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp ((jumpSet_card t S U).trans hu)
  have hm : p ∈ jumpSet t S U := by rw [hp]; simp
  have hpt : p.1 = t := (Finset.mem_filter.mp (jumpSet_subset t S U hm)).2
  have hit : i.1 = t := (Finset.mem_filter.mp hi).2
  have hle : p.2 ≤ i.2 := by
    have hv : e ∈ stepSpace S t i.2 := by
      rw [mem_stepSpace]
      intro k hk
      have hne : k ≠ j := by
        intro he
        rw [he] at hk
        exact lt_irrefl i.2 hk
      simp [e, hne]
    have hl : U ≤ stepSpace S t i.2 :=
      (Submodule.span_singleton_le_iff_mem e _).mpr hv
    exact (jumpSet_le_iff t S U i.2).mpr hl p hm
  have hge : i.2 ≤ p.2 := by
    have hl : U ≤ stepSpace S t p.2 := by
      rw [← jumpSet_le_iff, hp]
      simp
    have hv : e ∈ stepSpace S t p.2 :=
      (Submodule.span_singleton_le_iff_mem e _).mp hl
    by_contra h
    have hz := (mem_stepSpace t p.2 e).mp hv j (lt_of_not_ge h)
    exact zero_ne_one (hz.symm.trans ej)
  have hpi : p = i := Prod.ext (hpt.trans hit.symm) (le_antisymm hle hge)
  exact ⟨U, by rw [hp, hpi]⟩

end BLMMRPrimitive.Flags
end
