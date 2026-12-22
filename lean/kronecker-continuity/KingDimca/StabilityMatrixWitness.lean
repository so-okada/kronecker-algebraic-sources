import KroneckerCanonicalStableOrbit
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
A finite-dimensional subrepresentation is encoded by matrices B, C, and H
satisfying C_v B_v = 1 and M_a B_source(a) = B_target(a) H_a.
The stability criterion quantifies only over finitely many dimension vectors
and these matrix witnesses. Quantifier elimination and semialgebraicity are
separate statements; neither is asserted here.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Module KroneckerRingQuiverFamilies KroneckerFiniteQuiverHom
open scoped BigOperators

variable {V A : Type} (s t : A → V) (d : V → ℕ)

structure SubrepresentationMatrices (M : Family s t d ℂ) (e : V → ℕ) where
  inclusion : ∀ v, Matrix (Fin (d v)) (Fin (e v)) ℂ
  retraction : ∀ v, Matrix (Fin (e v)) (Fin (d v)) ℂ
  arrow : ∀ a, Matrix (Fin (e (t a))) (Fin (e (s a))) ℂ
  left_inverse : ∀ v, retraction v * inclusion v = 1
  invariant : ∀ a, M a * inclusion (s a) = inclusion (t a) * arrow a

namespace SubrepresentationMatrices

variable {s t d} {M : Family s t d ℂ} {e : V → ℕ}
  (W : SubrepresentationMatrices s t d M e)

theorem inclusion_injective (v : V) : Function.Injective (Matrix.toLin' (W.inclusion v)) := by
  have hleft : Function.LeftInverse (Matrix.toLin' (W.retraction v))
      (Matrix.toLin' (W.inclusion v)) := by
    intro x
    have h := congrArg (fun B => Matrix.toLin' B x) (W.left_inverse v)
    simpa using h
  exact hleft.injective

def toSubrep : Subrep (toRepresentation s t d M) where
  space v := LinearMap.range (Matrix.toLin' (W.inclusion v))
  invariant := by
    intro a x hx
    obtain ⟨y, rfl⟩ := hx
    refine ⟨Matrix.toLin' (W.arrow a) y, ?_⟩
    have h := congrArg (fun B => Matrix.toLin' B y) (W.invariant a)
    simpa [toRepresentation] using h.symm

theorem toSubrep_finrank (v : V) : finrank ℂ (W.toSubrep.space v) = e v := by
  change finrank ℂ (LinearMap.range (Matrix.toLin' (W.inclusion v))) = e v
  rw [LinearMap.finrank_range_of_inj (W.inclusion_injective v)]
  simp

end SubrepresentationMatrices

/-- Choose coordinates on each vertex subspace and a linear retraction. -/
theorem subrep_hasMatrixWitness (M : Family s t d ℂ)
    (U : Subrep (toRepresentation s t d M)) :
    Nonempty (SubrepresentationMatrices s t d M (fun v => finrank ℂ (U.space v))) := by
  classical
  let e : V → ℕ := fun v => finrank ℂ (U.space v)
  let E (v : V) : U.space v ≃ₗ[ℂ] Space (e v) := (Module.finBasis ℂ (U.space v)).equivFun
  let B (v : V) : Space (e v) →ₗ[ℂ] Space (d v) :=
    (U.space v).subtype.comp (E v).symm.toLinearMap
  have hB (v : V) : Function.Injective (B v) :=
    Subtype.val_injective.comp (E v).symm.injective
  let H (a : A) : Space (e (s a)) →ₗ[ℂ] Space (e (t a)) :=
    (E (t a)).toLinearMap.comp
      ((((toRepresentation s t d M).arrow a).comp (B (s a))).codRestrict (U.space (t a))
        (fun x => U.invariant a _ ((E (s a)).symm x).property))
  refine ⟨{
    inclusion := fun v => LinearMap.toMatrix' (B v)
    retraction := fun v => LinearMap.toMatrix' (B v).leftInverse
    arrow := fun a => LinearMap.toMatrix' (H a)
    left_inverse := ?_
    invariant := ?_
  }⟩
  · intro v
    apply Matrix.toLin'.injective
    simpa using
      LinearMap.leftInverse_comp_of_inj (LinearMap.ker_eq_bot.mpr (hB v))
  · intro a
    apply Matrix.toLin'.injective
    ext x
    simp [B, H, toRepresentation]

variable [Fintype V]

/-- A polynomial-matrix test indexed by the finite type of bounded dimension
vectors. No topology or semialgebraic closure theorem is used. -/
theorem stable_iff_matrixWitness (M : Family s t d ℂ) (θ : V → ℤ) :
    Stable θ (toRepresentation s t d M) ↔
      (∑ v, θ v * (d v : ℤ)) = 0 ∧
      ∀ e : (∀ v, Fin (d v + 1)),
        ∀ _W : SubrepresentationMatrices s t d M (fun v => (e v).val),
          0 < ∑ v, (e v).val → (∑ v, (e v).val) < ∑ v, d v →
            (∑ v, θ v * ((e v).val : ℤ)) < 0 := by
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    intro e W hn hp
    have hn' : 0 < size W.toSubrep := by
      simpa only [size, SubrepresentationMatrices.toSubrep_finrank] using hn
    have hp' : size W.toSubrep < ∑ v, d v := by
      simpa only [size, SubrepresentationMatrices.toSubrep_finrank] using hp
    simpa only [weight, SubrepresentationMatrices.toSubrep_finrank] using h W.toSubrep hn' hp'
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    intro U hn hp
    have hdim (v : V) : finrank ℂ (U.space v) ≤ d v := by
      have hi : Function.Injective (U.space v).subtype := Subtype.val_injective
      simpa [Space] using LinearMap.finrank_le_finrank_of_injective hi
    let e : ∀ v, Fin (d v + 1) := fun v =>
      ⟨finrank ℂ (U.space v), Nat.lt_succ_of_le (hdim v)⟩
    obtain ⟨W⟩ := subrep_hasMatrixWitness s t d M U
    exact h e W hn hp

end KingDimcaExperiment

#print axioms KingDimcaExperiment.subrep_hasMatrixWitness
#print axioms KingDimcaExperiment.stable_iff_matrixWitness
