import KroneckerBLMMRFlagOpenQuiver
import KroneckerBLMMRFlagPerturb
import KroneckerBLMMRFlagLine

/-!
# The weighted quiver of flag inclusions

The central vertices carry the terminal weights. Each inclusion vertex
carries the coefficient of the corresponding flag step. Intersecting a
pair of subspaces with the steps therefore recovers its filtered weight.
The first step on a nonempty arm has dimension one.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module KroneckerPublishedModuli

def starWeight (θ : Parameter) : TestVertex θ → ℤ
  | .inl t => θ.terminal t
  | .inr i => θ.coeff i.val

def star (m : ℕ) (θ : Parameter) (R : Finset Label) : Datum where
  V := TestVertex θ
  A := TestArrow m θ
  vertices := inferInstance
  arrows := inferInstance
  source := testSource m θ
  target := testTarget m θ
  dimension := testDim θ R
  weight := starWeight θ

def profile (θ : Parameter) {R : Finset Label} (U : Spaces R) : TestVertex θ → ℕ
  | .inl t => finrank ℂ (U t)
  | .inr i => finrank ℂ
      (U i.val.1 ⊓ stepSpace R i.val.1 i.val.2 : Submodule ℂ (Fibre R i.val.1))

theorem profile_weight (θ : Parameter) {R : Finset Label} (U : Spaces R) :
    (∑ v, starWeight θ v * (profile θ U v : ℤ)) = θ.wt U := by
  rw [Fintype.sum_sum_type, Parameter.wt]
  refine congrArg₂ (· + ·) rfl ?_
  exact (Finset.sum_subtype θ.steps (p := fun i => i ∈ θ.steps)
    (F := inferInstance) (fun _ => Iff.rfl) (fun i => θ.coeff i *
      (finrank ℂ (U i.1 ⊓ stepSpace R i.1 i.2 : Submodule ℂ (Fibre R i.1)) : ℤ))).symm

theorem profile_top (θ : Parameter) (R : Finset Label) :
    profile θ (⊤ : Spaces R) = testDim θ R := by
  funext v
  rcases v with t | i
  · simp [profile, testDim, Fibre, size]
  · change finrank ℂ ((⊤ : Submodule ℂ (Fibre R i.val.1)) ⊓ stepSpace R i.val.1 i.val.2 :
        Submodule ℂ (Fibre R i.val.1)) = finrank ℂ (stepSpace R i.val.1 i.val.2)
    rw [inf_eq_right.mpr le_top]

theorem profile_zero (θ : Parameter) (R : Finset Label) :
    profile θ (⊥ : Spaces R) = 0 := by
  funext v
  rcases v with t | i
  · simp [profile]
  · change finrank ℂ ((⊥ : Submodule ℂ (Fibre R i.val.1)) ⊓ stepSpace R i.val.1 i.val.2 :
        Submodule ℂ (Fibre R i.val.1)) = 0
    exact Submodule.finrank_eq_zero.mpr (inf_eq_left.mpr bot_le)

theorem star_balanced (m : ℕ) {θ : Parameter} {R : Finset Label}
    (h : θ.wt (⊤ : Spaces R) = 0) : Balanced (star m θ R) := by
  change (∑ v, starWeight θ v * (testDim θ R v : ℤ)) = 0
  rw [← profile_top θ R, profile_weight, h]

theorem star_acyclic (m : ℕ) (θ : Parameter) (R : Finset Label) :
    Acyclic (star m θ R) := by
  let level : TestVertex θ → ℕ
    | .inl false => 2
    | .inl true => 1
    | .inr _ => 0
  refine ⟨level, ?_⟩
  change ∀ e : TestArrow m θ, level (testSource m θ e) < level (testTarget m θ e)
  rintro (j | i)
  · exact Nat.lt_succ_self 1
  · change 0 < level (.inl i.val.1)
    cases i.val.1 <;> simp [level]

theorem test_dim_one {θ : Parameter} {R : Finset Label}
    (he : θ.steps = R) (hr : R.Nonempty) : ∃ u, testDim θ R u = 1 := by
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image R Prod.snd hr
  have hstep : i ∈ θ.steps := by rwa [he]
  refine ⟨.inr ⟨i,hstep⟩, ?_⟩
  change finrank ℂ (stepSpace R i.1 i.2) = 1
  have hs : (part i.1 R).filter (fun j => j.2 ≤ i.2) = {i} := by
    ext j
    rw [Finset.mem_filter, part, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hj,ht⟩,hle⟩
      exact Prod.ext ht (le_antisymm hle (hmin j hj))
    · rintro rfl
      exact ⟨⟨hi,rfl⟩,le_rfl⟩
  have h := jumpSet_step i.1 R ⊤ i.2
  rw [jumpSet_top, hs, Finset.card_singleton, inf_eq_right.mpr le_top] at h
  exact h.symm

end BLMMRPrimitive.Flags
end
