import KingWalterFiberStep
import KingWalterFiberZero
import KingWalterBallRanks

/-! For the punctured vector space of real dimension n + 1, a class
in degree n on the product is determined by all fibers and a section. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open Module

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem realCuts_detection (f : ι → E →L[ℝ] ℝ)
    (axes : ∀ i, ∃ z : E, f i z = 1 ∧ ∀ j, j ≠ i → f j z = 0)
    (s : Finset ι) (n : ℕ) (hn : s.card = n + 1) :
    fiberDetection (Set.univ ∩ realCuts f s : Set E) n := by
  let P := fun (W : Set E) (k : ℕ) =>
    (0 < k → W.Nonempty) ∧ (∀ m : ℕ, k = m + 1 → fiberDetection W m)
  have hp : P (Set.univ ∩ realCuts f s) s.card := by
    apply realCuts_induction P _ _ f axes s Set.univ convex_univ isOpen_univ (Set.mem_univ _)
    · intro W _
      exact ⟨fun h => by omega,fun m h => by omega⟩
    · intro L R hl hr hL hR k h
      refine ⟨fun _ => ?_,fun m hm => ?_⟩
      · obtain ⟨x⟩ := (inferInstance : Nonempty L)
        exact ⟨x.val,Or.inl x.property⟩
      · cases m with
        | zero => exact fiber_zero _
        | succ j =>
          exact union_detection L R hl hr (h.1 (by omega)) j (h.2 j (by omega))
  exact hp.2 n hn

theorem puncture_detection [FiniteDimensional ℝ E] (n : ℕ) (hn : finrank ℝ E = n + 1) :
    fiberDetection (Set.univ ∩ {v : E | v ≠ 0} : Set E) n := by
  let m := finrank ℝ E
  let e : E ≃L[ℝ] (Fin m → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let f (i : Fin m) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  have axes (i : Fin m) : ∃ z : E, f i z = 1 ∧ ∀ j, j ≠ i → f j z = 0 := by
    refine ⟨e.symm (Pi.single i 1),?_,fun j hj => ?_⟩
    · change e (e.symm _) i = 1
      rw [e.apply_symm_apply,Pi.single_eq_same]
    · change e (e.symm _) j = 0
      rw [e.apply_symm_apply,Pi.single_eq_of_ne hj]
  have he : realCuts f Finset.univ = {v : E | v ≠ 0} := by
    ext v
    constructor
    · rintro ⟨i,_,h⟩ rfl
      exact h (map_zero (f i))
    · intro h
      by_contra hx
      apply h
      apply e.injective
      rw [map_zero]
      funext i
      by_contra hi
      exact hx ⟨i,Finset.mem_univ i,hi⟩
  rw [← he]
  exact realCuts_detection f axes _ n (by rw [Finset.card_univ,Fintype.card_fin]; exact hn)

end KingWalterExperiment
