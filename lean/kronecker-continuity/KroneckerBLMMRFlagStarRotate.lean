import KroneckerBLMMRFlagStarGauge

/-! # Aligning a gauge translate by a unitary rotation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace BLMMRPrimitive.Flags
open KroneckerRingQuiverFamilies KingWalterExperiment
open scoped Matrix

theorem aligned_rotation {m : ℕ} {θ : Parameter} {R : Finset Label}
    (A : Blocks m R R) (g : StarGauge θ R) :
    ∃ Q ∈ rotations (star m θ R),
      let M := rotate (star m θ R) Q (basisAction (star m θ R) g (testFamily θ A))
      Aligned (m := m) (θ := θ) (R := R) M ∧ FilteredIso A (extract M) := by
  choose U hu hstep using fun t => filtered_qr R t (g (.inl t))
  let Q : ∀ v : TestVertex θ, Matrix (Fin (testDim θ R v)) (Fin (testDim θ R v)) ℂ := fun
    | .inl t => (U t)ᴴ
    | .inr _ => 1
  have hQ : ∀ v : TestVertex θ, (Q v)ᴴ * Q v = 1 := by
    rintro (t | i)
    · change ((U t)ᴴ)ᴴ * (U t)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]
      exact mul_eq_one_comm.mp (hu t)
    · simp [Q]
  let f : StarGauge θ R := fun v => ⟨(Q v)ᴴ,Q v,hQ v,mul_eq_one_comm.mp (hQ v)⟩
  have hfg : ∀ t k x, x ∈ stepSpace R t k →
      onCentre (θ := θ) (R := R) (f * g) t x ∈ stepSpace R t k := by
    intro t k x hx
    let G : Matrix (Fin (size t R)) (Fin (size t R)) ℂ := (g (.inl t)).val
    change (centralEquiv R t).symm ((((U t)ᴴ)ᴴ * G).mulVec
      (centralEquiv R t x)) ∈ stepSpace R t k
    rw [Matrix.conjTranspose_conjTranspose]
    exact hstep t k x hx
  refine ⟨Q,hQ,?_⟩
  have h := aligned_action (θ := θ) A (f * g) hfg
  dsimp only at h
  rw [gauge_mul (testSource m θ) (testTarget m θ) (testDim θ R) f g] at h
  exact h

end BLMMRPrimitive.Flags
end
