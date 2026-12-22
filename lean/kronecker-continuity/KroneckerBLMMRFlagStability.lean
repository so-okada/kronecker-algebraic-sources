import KroneckerBLMMRFlagCoordinates
import KroneckerBLMMRFlagRank

/-!
# Hom vanishing for filtered Kronecker representations

The weights of the two central spaces may have either sign. A flag step
has nonnegative weight. For an invariant pair of central subspaces use
the induced flags, as in Lemma 2 of the flag proof notes linked from ../BLMMR-PRIMITIVE.md. A filtered map need not
be strict on the filtrations. The rank estimate is therefore an inequality.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module
open scoped BigOperators

structure Parameter where
  steps : Finset Label
  terminal : Bool → ℤ
  coeff : Label → ℤ
  nonneg : ∀ i ∈ steps, 0 ≤ coeff i

abbrev Spaces (S : Finset Label) := ∀ t : Bool, Submodule ℂ (Fibre S t)

variable {m : ℕ} {S T : Finset Label}

def Invariant (A : Blocks m S S) (U : Spaces S) : Prop :=
  ∀ (e : Fin m) (x : Fibre S true), x ∈ U true → arrowMap A e x ∈ U false

def Parameter.wt (θ : Parameter) (U : Spaces S) : ℤ :=
  (∑ t : Bool, θ.terminal t * (finrank ℂ (U t) : ℤ)) +
    ∑ i ∈ θ.steps, θ.coeff i *
      (finrank ℂ (U i.1 ⊓ stepSpace S i.1 i.2 : Submodule ℂ (Fibre S i.1)) : ℤ)

def Parameter.Stable (θ : Parameter) (A : Blocks m S S) : Prop :=
  θ.wt (⊤ : Spaces S) = 0 ∧
    ∀ U : Spaces S, Invariant A U → U ≠ ⊥ → U ≠ ⊤ → θ.wt U < 0

theorem Parameter.Stable.bound {θ : Parameter} {A : Blocks m S S}
    (h : θ.Stable A) {U : Spaces S} (hi : Invariant A U) :
    θ.wt U ≤ 0 ∧ (θ.wt U = 0 → U = ⊥ ∨ U = ⊤) := by
  by_cases h₀ : U = ⊥
  · refine ⟨?_, fun _ => .inl h₀⟩
    rw [h₀]
    unfold Parameter.wt
    apply le_of_eq
    rw [show (∑ t : Bool, θ.terminal t * (finrank ℂ ((⊥ : Spaces S) t) : ℤ)) = 0 by simp,
      zero_add]
    apply Finset.sum_eq_zero
    intro i _
    have hz : finrank ℂ ((⊥ : Spaces S) i.1 ⊓ stepSpace S i.1 i.2 :
        Submodule ℂ (Fibre S i.1)) = 0 :=
      Submodule.finrank_eq_zero.mpr (inf_eq_left.mpr bot_le)
    rw [hz, Nat.cast_zero, mul_zero]
  by_cases h₁ : U = ⊤
  · exact ⟨le_of_eq (by rw [h₁, h.1]), fun _ => .inr h₁⟩
  have hn := h.2 U hi h₀ h₁
  exact ⟨hn.le, fun he => (hn.ne he).elim⟩

def kernels (f : Changes S T) : Spaces S := fun t => LinearMap.ker (filterMap f t)
def images (f : Changes S T) : Spaces T := fun t => LinearMap.range (filterMap f t)

theorem invariant_kernel_image (A : Blocks m S S) (C : Blocks m T T)
    (f : Changes S T) (hf : Intertwines A C f) :
    Invariant A (kernels f) ∧ Invariant C (images f) := by
  constructor
  · intro e x hx
    change filterMap f true x = 0 at hx
    change filterMap f false (arrowMap A e x) = 0
    rw [filterMap_commutes A C f hf, hx, map_zero]
  · intro e y hy
    obtain ⟨x, hx⟩ := hy
    refine ⟨arrowMap A e x, ?_⟩
    rw [filterMap_commutes A C f hf, hx]

/-- The central rank formula is exact. Intersecting the image with a
flag step can only increase the rank relative to the restricted image. -/
theorem weight_kernel_image (θ : Parameter) (f : Changes S T) :
    θ.wt (⊤ : Spaces S) ≤ θ.wt (kernels f) + θ.wt (images f) := by
  have center (t : Bool) :
      θ.terminal t * (finrank ℂ ((⊤ : Spaces S) t) : ℤ) =
        θ.terminal t * (finrank ℂ (kernels f t) : ℤ) +
        θ.terminal t * (finrank ℂ (images f t) : ℤ) := by
    have he := (filterMap f t).finrank_range_add_finrank_ker
    change θ.terminal t * (finrank ℂ (⊤ : Submodule ℂ (Fibre S t)) : ℤ) = _
    rw [← mul_add, ← Nat.cast_add, finrank_top]
    unfold kernels images
    rw [add_comm (finrank ℂ (LinearMap.ker (filterMap f t))), he]
  unfold Parameter.wt
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl (fun t _ => center t))) ?_
  apply Finset.sum_le_sum
  intro i hi
  have he := filtered_rank (filterMap f i.1) (stepSpace S i.1 i.2) (stepSpace T i.1 i.2)
    (filterMap_step f i.1 i.2)
  have ht : (⊤ : Spaces S) i.1 ⊓ stepSpace S i.1 i.2 = stepSpace S i.1 i.2 :=
    inf_eq_right.mpr le_top
  rw [ht, ← mul_add, ← Nat.cast_add]
  unfold kernels images
  apply mul_le_mul_of_nonneg_left _ (θ.nonneg i hi)
  exact_mod_cast he

/-- At a wall the factors have a common parameter. If a nonzero
intertwiner exists, the two central dimension pairs coincide. -/
theorem same_sizes_of_nonzero {θ : Parameter} {A : Blocks m S S} {C : Blocks m T T}
    (hA : θ.Stable A) (hC : θ.Stable C)
    (f : Changes S T) (hf : Intertwines A C f) (hn : f ≠ 0) :
    ∀ t, size t S = size t T := by
  obtain ⟨hK, hI⟩ := invariant_kernel_image A C f hf
  obtain ⟨hk, hk'⟩ := hA.bound hK
  obtain ⟨hi, hi'⟩ := hC.bound hI
  have hw := weight_kernel_image θ f
  rw [hA.1] at hw
  have hker : kernels f = ⊥ := by
    rcases hk' (by omega) with h | h
    · exact h
    · exfalso
      apply hn
      apply filterMap_zero
      intro t
      exact LinearMap.ker_eq_top.mp (congrFun h t)
  have him : images f = ⊤ := by
    rcases hi' (by omega) with h | h
    · exfalso
      apply hn
      apply filterMap_zero
      intro t
      exact LinearMap.range_eq_bot.mp (congrFun h t)
    · exact h
  intro t
  have he : finrank ℂ (images f t) + finrank ℂ (kernels f t) = finrank ℂ (Fibre S t) :=
    (filterMap f t).finrank_range_add_finrank_ker
  rw [him, hker] at he
  simpa [Fibre, size, Module.finrank_pi] using he.symm

/-- Distinct central dimensions suffice, as is the case for a transverse
crossing of two source fractions. -/
theorem stable_coboundary_injective {θ : Parameter} {A : Blocks m S S} {C : Blocks m T T}
    (hA : θ.Stable A) (hC : θ.Stable C)
    (hd : ¬ ∀ t, size t S = size t T) :
    Function.Injective (coboundary A C) := by
  rw [coboundary_injective_iff]
  intro f hf
  by_contra hn
  exact hd (same_sizes_of_nonzero hA hC f hf hn)

end BLMMRPrimitive.Flags
end
