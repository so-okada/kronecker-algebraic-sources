import KroneckerAlgebraic.BalanceSpecialization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.FractionRing
/-! Irreducible relations and separability at a transcendental point for Lemma 5.5. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic
open Polynomial

/-- Select an irreducible annihilator without introducing a global axiom. -/
theorem exists_irreducible_annihilator {H : PowerSeries ℚ}
    (ha : IsAlgebraic (Polynomial ℚ) H) :
    ∃ A : Polynomial (Polynomial ℚ), Irreducible A ∧ aeval H A = 0 ∧ 0 < A.natDegree := by
  obtain ⟨P, hP, hPH⟩ := ha
  have hf : ∀ Q : Polynomial (Polynomial ℚ), Q ≠ 0 → aeval H Q = 0 →
      ∃ A : Polynomial (Polynomial ℚ), Irreducible A ∧ aeval H A = 0 := by
    intro Q
    induction Q using WfDvdMonoid.induction_on_irreducible with
    | zero => intro h; exact (h rfl).elim
    | unit Q hQ =>
      intro _ h
      have hu := hQ.map (aeval H).toRingHom
      change IsUnit (aeval H Q) at hu
      rw [h] at hu
      exact hu.ne_zero rfl |>.elim
    | mul Q A hQ hA ih =>
      intro _ h
      rw [map_mul] at h
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨A, hA, h⟩
      · exact ih hQ h
  obtain ⟨A, hA, hAH⟩ := hf P hP hPH
  refine ⟨A, hA, hAH, Nat.pos_of_ne_zero ?_⟩
  intro hd
  have he := eq_C_of_natDegree_eq_zero hd
  rw [he, aeval_C] at hAH
  have hzero : A.coeff 0 = 0 := by
    apply Polynomial.coe_injective ℚ
    simpa only [PowerSeries.algebraMap_apply', Algebra.algebraMap_self,
      PowerSeries.map_id, Polynomial.coe_zero, id_eq] using hAH
  exact hA.ne_zero (by rw [he, hzero, C_0])

/-- Evaluation at a transcendental real number preserves separability of a
nonconstant irreducible rational bivariate polynomial. -/
theorem irreducible_specialization_separable (A : Polynomial (Polynomial ℚ))
    (hA : Irreducible A) (hd : A.natDegree ≠ 0) (ρ : ℝ) (hρ : Transcendental ℚ ρ) :
    (A.map (aeval ρ).toRingHom).Separable := by
  let K := FractionRing (Polynomial ℚ)
  let g : Polynomial ℚ →+* ℝ := (aeval ρ).toRingHom
  have hg : Function.Injective g := transcendental_iff_injective.mp hρ
  let e : K →+* ℝ := IsFractionRing.lift (K := K) hg
  have hi : Irreducible (A.map (algebraMap (Polynomial ℚ) K)) :=
    ((hA.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map).mp hA
  have hs := hi.separable.map (f := e)
  have he : e.comp (algebraMap (Polynomial ℚ) K) = (aeval ρ).toRingHom := by
    apply RingHom.ext
    intro p
    change e (algebraMap (Polynomial ℚ) K p) = g p
    simp only [e, IsFractionRing.lift, IsLocalization.lift_eq]
  rw [Polynomial.map_map, he] at hs
  exact hs

end KroneckerAlgebraic
