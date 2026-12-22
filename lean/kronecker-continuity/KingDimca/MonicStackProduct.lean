import MonicStack

/-!
# Products of monic stacks

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set

variable {X F T ι : Type} [TopologicalSpace X] [TopologicalSpace F]
    [TopologicalSpace T] [Finite ι]

def meetAt {A : Type} [TopologicalSpace A] (U : Set A) (p q : A → ℝ) (x : A) : Prop :=
  ∃ t, (x, t) ∈ sectionLimits U p ∧ (x, t) ∈ sectionLimits U q

def limitingHeights {A : Type} [TopologicalSpace A] {m : ℕ}
    (U : Set A) (θ : Fin m → A → ℝ) (x : A) : Set ℝ :=
  {t | (x, t) ∈ closure (⋃ i, (fun y => (y, θ i y)) '' U)}

/-- A lifting step using equations and limiting heights on the original
strata. Neither extensions of the sections nor compatible line maps are inputs. -/
theorem glued_monic_stack_product (e : X ≃ₜ F × T) (t₀ : T)
    (D : ι → Set X) (hd : ∀ i, IsClosed (D i)) (cover : ∀ x, ∃ i, x ∈ D i)
    (stable : ∀ i (x : D i), e.symm ((e x.val).1, t₀) ∈ D i)
    (k : ι → ℕ) (θ : ∀ i, Fin (k i) → D i → ℝ)
    (U : ∀ i, Set (D i)) (active : ∀ x, ∃ i, ∃ h : x ∈ D i, (⟨x, h⟩ : D i) ∈ U i)
    (reset : ∀ i (x : D i), x ∈ U i → (⟨e.symm ((e x.val).1, t₀), stable i x⟩ : D i) ∈ U i)
    (dense : ∀ i, Dense (U i)) (conn : ∀ i, ConnectedApproach (U i))
    (ct : ∀ i l, ContinuousOn (θ i l) (U i))
    (mt : ∀ i x, x ∈ U i → Monotone fun l => θ i l x)
    (n : ι → ℕ) (a : ∀ i, Fin (n i) → D i → ℝ) (ca : ∀ i l, Continuous (a i l))
    (root : ∀ i l x, x ∈ U i → θ i l x ^ n i = ∑ m, a i m x * θ i l x ^ m.val)
    (same : ∀ i (x y : D i), (e x.val).1 = (e y.val).1 → ∀ l m,
      meetAt (U i) (θ i l) (θ i m) x ↔ meetAt (U i) (θ i l) (θ i m) y)
    (match_on : ∀ i j x (hi : x ∈ D i) (hj : x ∈ D j),
      limitingHeights (U i) (θ i) ⟨x, hi⟩ = limitingHeights (U j) (θ j) ⟨x, hj⟩)
    (S : Set (X × ℝ))
    (cells : ∀ i, ∃ I J, ∀ x ∈ U i, ∀ t, (x.val, t) ∈ S ↔ (x, t) ∈ selectedStack (θ i) I J) :
    ∃ u : S ≃ₜ {z : F × ℝ // (e.symm (z.1, t₀), z.2) ∈ S} × T,
      ∀ z, (u z).2 = (e z.val.1).2 ∧ (u z).1.val.1 = (e z.val.1).1 := by
  choose g hg mg _ eq lim using fun i =>
    extend_monic_stack (dense i) (conn i) (θ i) (ct i) (mt i) (a i) (ca i) (root i)
  have coll (i) (x : D i) (l m : Fin (k i)) :
      g i l x = g i m x ↔ meetAt (U i) (θ i l) (θ i m) x := by
    constructor
    · intro h
      exact ⟨_, (lim i l x _).mpr h, (lim i m x _).mpr rfl⟩
    · rintro ⟨t, ht, ht'⟩
      exact ((lim i l x t).mp ht).trans ((lim i m x t).mp ht').symm
  refine glued_stack_product e t₀ D hd cover stable k (fun i l => g i l)
    (fun i l => (g i l).continuous) mg ?_ ?_ U active reset S ?_
  · intro i x y h l m
    exact (coll i x l m).trans ((same i x y h l m).trans (coll i y l m).symm)
  · intro i j x hi hj
    exact (eq i ⟨x, hi⟩).trans ((match_on i j x hi hj).trans (eq j ⟨x, hj⟩).symm)
  · intro i
    obtain ⟨I, J, h⟩ := cells i
    refine ⟨I, J, ?_⟩
    intro x hx t
    rw [h x hx t]
    simp only [selectedStack, mem_ofPred_eq, TauCeti.mem_sectionSet, TauCeti.mem_sectorSet,
      show ∀ l, g i l x = θ i l x from fun l => hg i l hx]

end KingDimcaExperiment

#print axioms KingDimcaExperiment.glued_monic_stack_product
