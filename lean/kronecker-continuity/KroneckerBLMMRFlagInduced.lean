import KroneckerBLMMRFlagJumpSet
import KroneckerBLMMRFlagStability
import KroneckerBLMMRFlagPartitions

/-!
# Stability for central arrows with their coordinate flags

For a pair of subspaces, collect the jumps on the two arms. We test
stability using the rational slope of this set. The stable locus is a
set of complex matrix tuples in bases adapted to the two flags.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

variable {m : ℕ} {R : Finset Label} {w : Label → ℚ} {x y : ℚ}

def jumps (U : Spaces R) : Finset Label :=
  jumpSet false R (U false) ∪ jumpSet true R (U true)

theorem jumps_subset (U : Spaces R) : jumps U ⊆ R := by
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · exact (Finset.mem_filter.mp (jumpSet_subset false R (U false) h)).1
  · exact (Finset.mem_filter.mp (jumpSet_subset true R (U true) h)).1

theorem part_jumps (U : Spaces R) (t : Bool) : part t (jumps U) = jumpSet t R (U t) := by
  have typed (s : Bool) (i : Label) (hi : i ∈ jumpSet s R (U s)) : i.1 = s :=
    (Finset.mem_filter.mp (jumpSet_subset s R (U s) hi)).2
  ext i
  rw [part, Finset.mem_filter, jumps, Finset.mem_union]
  constructor
  · rintro ⟨h, ht⟩
    rcases h with h | h
    · rw [← ht, typed false i h]
      exact h
    · rw [← ht, typed true i h]
      exact h
  · intro h
    refine ⟨?_,typed t i h⟩
    cases t
    · exact .inl h
    · exact .inr h

theorem size_jumps (U : Spaces R) (t : Bool) : size t (jumps U) = finrank ℂ (U t) := by
  rw [size, part_jumps, jumpSet_card]

theorem jumps_nonempty {U : Spaces R} (h : U ≠ ⊥) : (jumps U).Nonempty := by
  apply Finset.ne_empty_iff_nonempty.mp
  intro he
  apply h
  funext t
  apply Submodule.finrank_eq_zero.mp
  rw [← size_jumps U t, he]
  simp [size, part]

theorem jumps_proper {U : Spaces R} (h : U ≠ ⊤) : jumps U ≠ R := by
  intro he
  apply h
  funext t
  apply Submodule.eq_top_of_finrank_eq
  rw [← size_jumps U t, he]
  simp [size, Fibre]

theorem jumps_top (R : Finset Label) : jumps (⊤ : Spaces R) = R := by
  apply Finset.eq_of_subset_of_card_le (jumps_subset _)
  rw [card_eq_sizes R, card_eq_sizes (jumps _), size_jumps, size_jumps]
  simp [Fibre, size]

def SlopeStable (w : Label → ℚ) (x : ℚ) (A : Blocks m R R) : Prop :=
  ∀ U : Spaces R, Invariant A U → U ≠ ⊥ → U ≠ ⊤ → slope w x (jumps U) < slope w x R

def locus (m : ℕ) (w : Label → ℚ) (x : ℚ) (R : Finset Label) : Set (Blocks m R R) :=
  { A | SlopeStable w x A }

theorem locus_eq (m : ℕ) (h : SameTests w x y R) : locus m w x R = locus m w y R := by
  ext A
  change SlopeStable w x A ↔ SlopeStable w y A
  constructor
  · intro hx U hi hn hp
    exact (h.proper (jumps_nonempty hn) (jumps_subset U) (jumps_proper hp)).mp (hx U hi hn hp)
  · intro hy U hi hn hp
    exact (h.proper (jumps_nonempty hn) (jumps_subset U) (jumps_proper hp)).mpr (hy U hi hn hp)

end BLMMRPrimitive.Flags
end
