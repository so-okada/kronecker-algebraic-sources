import SectionLimits
import Mathlib.Algebra.Polynomial.Roots

/-!
# Sections of monic polynomials

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set

variable {n : ℕ}

/-- A Cauchy bound in a form continuous in the coefficients. -/
theorem section_root_bound (a : Fin n → ℝ) {t : ℝ}
    (ht : t ^ n = ∑ i, a i * t ^ i.val) :
    |t| ≤ 1 + ∑ i, |a i| := by
  have hn : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases le_or_gt |t| 1 with h | h
  · exact h.trans (le_add_of_nonneg_right hn)
  have hp : 0 < |t| := zero_lt_one.trans h
  have he : |t| ^ n = |∑ i, a i * t ^ i.val| := by rw [← abs_pow, ht]
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply le_of_mul_le_mul_right _ (pow_pos hp n)
  calc
    |t| * |t| ^ n ≤ |t| * ∑ i, |a i * t ^ i.val| :=
      mul_le_mul_of_nonneg_left (he.le.trans (Finset.abs_sum_le_sum_abs _ _)) hp.le
    _ ≤ (∑ i, |a i|) * |t| ^ n := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_pow, mul_left_comm, ← pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le i.isLt) (abs_nonneg _)

open Polynomial in
theorem finite_section_roots (a : Fin n → ℝ) :
    {t : ℝ | t ^ n = ∑ i, a i * t ^ i.val}.Finite := by
  classical
  let p : Polynomial ℝ := X ^ n - ∑ i, C (a i) * X ^ i.val
  have ev (t : ℝ) : p.eval t = t ^ n - ∑ i, a i * t ^ i.val := by
    change evalRingHom t p = _
    unfold p
    rw [map_sub, map_pow, map_sum]
    simp only [map_mul, map_pow, coe_evalRingHom, eval_X, eval_C]
  have hp : p ≠ 0 := by
    intro h
    let t : ℝ := 2 + ∑ i, |a i|
    have eq := ev t
    rw [h, eval_zero] at eq
    have hb := section_root_bound a (sub_eq_zero.mp eq.symm)
    have hi := le_abs_self t
    unfold t at *
    linarith
  apply (p.roots.toFinset.finite_toSet).subset
  intro t ht
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots hp).mpr
  change p.eval t = 0
  rw [ev]
  exact sub_eq_zero.mpr ht

variable {X : Type} [TopologicalSpace X]

/-- No a priori extension or root bound on the frontier is required. -/
theorem extend_monic_section {U : Set X} {f : X → ℝ} (hd : Dense U)
    (hu : ConnectedApproach U) (hf : ContinuousOn f U)
    (a : Fin n → X → ℝ) (ha : ∀ i, Continuous (a i))
    (root : ∀ x ∈ U, f x ^ n = ∑ i, a i x * f x ^ i.val) :
    ∃ g : C(X, ℝ), EqOn g f U ∧
      (∀ x, g x ^ n = ∑ i, a i x * g x ^ i.val) ∧
      ∀ x t, (x, t) ∈ sectionLimits U f ↔ g x = t := by
  let b := fun x => 1 + ∑ i, |a i x|
  have cb : Continuous b := by unfold b; fun_prop
  have bound (x : X) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ K : Set ℝ, IsCompact K ∧ MapsTo f (U ∩ W) K := by
    let r := b x + 1
    refine ⟨{y | b y < r}, isOpen_lt cb continuous_const, show b x < r from lt_add_one (b x),
      Icc (-r) r, isCompact_Icc, ?_⟩
    intro y hy
    have h : |f y| ≤ b y := section_root_bound (fun i => a i y) (root y hy.1)
    exact abs_le.mp (h.trans (show b y < r from hy.2).le)
  have sub : sectionLimits U f ⊆
      {z : X × ℝ | z.2 ^ n = ∑ i, a i z.1 * z.2 ^ i.val} := by
    apply closure_minimal
    · rintro _ ⟨x, hx, rfl⟩
      exact root x hx
    · exact isClosed_eq (by fun_prop) (by fun_prop)
  have fin (x) : {s | (x, s) ∈ sectionLimits U f}.Finite :=
    (finite_section_roots (fun i => a i x)).subset fun _ ht => sub ht
  obtain ⟨g, hg, eq⟩ := extend_section_of_finite_limits hd hu hf bound fin
  exact ⟨g, hg, fun x => sub ((eq x (g x)).mpr rfl), eq⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.section_root_bound
#print axioms KingDimcaExperiment.finite_section_roots
#print axioms KingDimcaExperiment.extend_monic_section
