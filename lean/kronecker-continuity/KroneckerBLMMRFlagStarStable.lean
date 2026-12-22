import KroneckerBLMMRFlagStarWeight
import KroneckerBLMMRFlagOpenPull
import KroneckerBLMMRFlagOpenPush

/-!
# Stability of the star representation

The dimensions of a subrepresentation at the step vertices are bounded
by the dimensions of the corresponding intersections. A strict deficit
at any step strictly lowers the weight. Hence a nonnegative weight
forces the entire dimension vector to be the zero or the full profile.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags
open Module

variable {m : ℕ} {R : Finset Label} {θ : Parameter} {A : Blocks m R R}

theorem testProfile_of_nonnegative (hp : ∀ i ∈ θ.steps, 0 < θ.coeff i) (hs : θ.Stable A)
    {e : TestVertex θ → ℕ} (h : TestProfile θ A e)
    (hn : 0 ≤ ∑ v, starWeight θ v * (e v : ℤ)) :
    e = 0 ∨ e = testDim θ R := by
  obtain ⟨U,hi,hc,hf⟩ := h
  obtain ⟨hu,hz⟩ := hs.bound hi
  have hle (v : TestVertex θ) :
      starWeight θ v * (e v : ℤ) ≤ starWeight θ v * (profile θ U v : ℤ) := by
    cases v with
    | inl t =>
      have he : e (.inl t) = profile θ U (.inl t) := (hc t).symm
      exact le_of_eq (by rw [he])
    | inr i =>
      have he : e (.inr i) ≤ profile θ U (.inr i) := hf i
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast he) (hp i.val i.property).le
  have hw : (∑ v, starWeight θ v * (e v : ℤ)) ≤ θ.wt U := by
    rw [← profile_weight θ U]
    exact Finset.sum_le_sum (fun v _ => hle v)
  have he : e = profile θ U := by
    funext v
    cases v with
    | inl t => exact (hc t).symm
    | inr i =>
      by_contra hne
      have hd : e (.inr i) < profile θ U (.inr i) := lt_of_le_of_ne (hf i) hne
      have hlt : starWeight θ (.inr i) * (e (.inr i) : ℤ) <
          starWeight θ (.inr i) * (profile θ U (.inr i) : ℤ) :=
        mul_lt_mul_of_pos_left (by exact_mod_cast hd) (hp i.val i.property)
      have hsum := Finset.sum_lt_sum (s := Finset.univ) (fun v _ => hle v)
        ⟨.inr i, Finset.mem_univ _, hlt⟩
      rw [profile_weight θ U] at hsum
      exact (not_lt_of_ge (hu.trans hn)) hsum
  rcases hz (le_antisymm hu (hn.trans hw)) with hbot | htop
  · left
    rw [he, hbot, profile_zero]
  · right
    rw [he, htop, profile_top]

theorem stable_testFamily (hp : ∀ i ∈ θ.steps, 0 < θ.coeff i) (hs : θ.Stable A) :
    KroneckerFiniteQuiverHom.Stable (starWeight θ)
      (KroneckerRingQuiverFamilies.toRepresentation (testSource m θ) (testTarget m θ)
        (testDim θ R) (testFamily θ A)) := by
  constructor
  · rw [← profile_top θ R, profile_weight]
    exact hs.1
  intro W hn hproper
  let e : TestVertex θ → ℕ := fun v => finrank ℂ (W.space v)
  have ht := profile_of_subrep θ A e ⟨W, fun _ => rfl⟩
  change 0 < ∑ v, e v at hn
  change (∑ v, e v) < ∑ v, testDim θ R v at hproper
  change (∑ v, starWeight θ v * (e v : ℤ)) < 0
  by_contra h
  rcases testProfile_of_nonnegative hp hs ht (le_of_not_gt h) with hz | hfull
  · rw [hz] at hn
    simp at hn
  · rw [hfull] at hproper
    exact (lt_irrefl _) hproper

end BLMMRPrimitive.Flags
