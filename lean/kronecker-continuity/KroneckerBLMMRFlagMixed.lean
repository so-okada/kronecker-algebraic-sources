import KroneckerBLMMRFlagExtreme

/-!
# The two pure parts of a mixed subset at the initial parameter

Their rates are zero and one. At a parameter below all wall times,
the sink part has the larger slope.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

theorem mixed_initial {L R : Finset Label} {w : Label → ℚ} {x : ℚ}
    (hx : ∀ c ∈ times L w, x < c) (hg : Generic L w) (hR : R ⊆ L)
    (hs : (part false R).Nonempty) (ht : (part true R).Nonempty) :
    slope w x (part true R) < slope w x (part false R) := by
  have sub (t : Bool) : part t R ⊆ L :=
    fun _ hi => hR (Finset.mem_filter.mp hi).1
  have hd : Disjoint (part true R) (part false R) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    exact Bool.false_ne_true
      ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hi).2)
  have h₀ : part true (part false R) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hj, he⟩ := Finset.mem_filter.mp hi
    exact Finset.disjoint_left.mp hd
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, he⟩) hj
  have h₁ : part true (part true R) = part true R := by
    ext i
    exact ⟨fun hi => (Finset.mem_filter.mp hi).1,
      fun hi => Finset.mem_filter.mpr ⟨hi, (Finset.mem_filter.mp hi).2⟩⟩
  have hn : ((part true R).card : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ht).ne'
  have hr : rate (part false R) < rate (part true R) := by
    rw [rate, rate, size, size, h₀, h₁, Finset.card_empty, Nat.cast_zero,
      zero_div, div_self hn]
    exact zero_lt_one
  obtain ⟨c, hc, he⟩ := crossing_of_rate
    (mem_family.mpr ⟨sub true, ht⟩) (mem_family.mpr ⟨sub false, hs⟩) hd hr hg
  exact (slope_turn (hx c hc) (show c < c + 1 by linarith) he hr).1

end BLMMRPrimitive.Flags
