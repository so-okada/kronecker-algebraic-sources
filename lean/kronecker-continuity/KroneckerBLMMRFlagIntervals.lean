import Mathlib

/-!
# Chaining local comparisons across a finite set of walls

When two distinct walls lie strictly inside the interval, choose a
rational cut between them that avoids every wall. Both subintervals
then have strictly fewer interior walls.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

private theorem cut_outside (W : Finset ℚ) (x y : ℚ) (h : x < y) :
    ∃ z : ℚ, x < z ∧ z < y ∧ z ∉ W := by
  induction W using Finset.induction_on generalizing y with
  | empty =>
    obtain ⟨z, hx, hy⟩ := exists_between h
    exact ⟨z, hx, hy, by simp⟩
  | @insert a W _ ih =>
    by_cases ha : x < a ∧ a < y
    · obtain ⟨z, hx, hz, hn⟩ := ih a ha.1
      exact ⟨z, hx, hz.trans ha.2, by simp [hz.ne, hn]⟩
    · obtain ⟨z, hx, hy, hn⟩ := ih y h
      have hne : z ≠ a := by
        intro he
        subst a
        exact ha ⟨hx, hy⟩
      exact ⟨z, hx, hy, by simp [hne, hn]⟩

/-- It suffices to compare chambers across at most one interior wall.
No endpoint and no intermediate cut used in the induction lies in W. -/
theorem interval_chain (W : Finset ℚ) (P : ℚ → ℚ → Prop)
    (htrans : ∀ x y z, P x y → P y z → P x z)
    (hstep : ∀ x y, x < y → x ∉ W → y ∉ W →
      (∀ c ∈ W, x < c → c < y → ∀ d ∈ W, x < d → d < y → c = d) → P x y)
    (x y : ℚ) (hxy : x < y) (hx : x ∉ W) (hy : y ∉ W) : P x y := by
  let inside (u v : ℚ) := W.filter (fun c => u < c ∧ c < v)
  suffices h : ∀ n : ℕ, ∀ u v : ℚ, u < v → u ∉ W → v ∉ W →
      (inside u v).card ≤ n → P u v from
    h _ x y hxy hx hy le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v huv hu hv hbound
    by_cases hp : ∃ a ∈ inside u v, ∃ b ∈ inside u v, a < b
    · obtain ⟨a, ha, b, hb, hab⟩ := hp
      obtain ⟨z, haz, hzb, hz⟩ := cut_outside W a b hab
      have huz := (Finset.mem_filter.mp ha).2.1.trans haz
      have hzv := hzb.trans (Finset.mem_filter.mp hb).2.2
      have hleft : (inside u z).card < (inside u v).card := by
        apply Finset.card_lt_card
        constructor
        · intro c hc
          obtain ⟨hw, huc, hcz⟩ := Finset.mem_filter.mp hc
          exact Finset.mem_filter.mpr ⟨hw, huc, hcz.trans hzv⟩
        · intro hsub
          exact (not_lt_of_ge hzb.le) (Finset.mem_filter.mp (hsub hb)).2.2
      have hright : (inside z v).card < (inside u v).card := by
        apply Finset.card_lt_card
        constructor
        · intro c hc
          obtain ⟨hw, hzc, hcv⟩ := Finset.mem_filter.mp hc
          exact Finset.mem_filter.mpr ⟨hw, huz.trans hzc, hcv⟩
        · intro hsub
          exact (not_lt_of_ge haz.le) (Finset.mem_filter.mp (hsub ha)).2.1
      exact htrans u z v
        (ih _ (hleft.trans_le hbound) u z huz hu hz le_rfl)
        (ih _ (hright.trans_le hbound) z v hzv hz hv le_rfl)
    · apply hstep u v huv hu hv
      intro c hc huc hcv d hd hud hdv
      have hc' : c ∈ inside u v := Finset.mem_filter.mpr ⟨hc, huc, hcv⟩
      have hd' : d ∈ inside u v := Finset.mem_filter.mpr ⟨hd, hud, hdv⟩
      exact le_antisymm (le_of_not_gt (fun h => hp ⟨d, hd', c, hc', h⟩))
        (le_of_not_gt (fun h => hp ⟨c, hc', d, hd', h⟩))

end BLMMRPrimitive.Flags
