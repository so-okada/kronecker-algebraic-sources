import MonicSections
import SpatialDirection
import VerticalExtension

/-!
# Spatial charts

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti MvPolynomial

/-- Normalize the root equation by the actual leading coefficient. -/
theorem normalized_root_eq {q : Polynomial ℝ} {d : ℕ} (hn : q ≠ 0)
    (hd : q.natDegree = d) {t : ℝ} (ht : q.IsRoot t) :
    t ^ d = ∑ i : Fin d, (-q.coeff i.val / q.coeff d) * t ^ i.val := by
  have nz : q.coeff d ≠ 0 := by
    rw [← hd, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hn
  have sub : q.support ⊆ Finset.range (d + 1) := by
    intro i hi
    rw [Finset.mem_range]
    by_contra! h
    exact (Polynomial.mem_support_iff.mp hi)
      (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  have e : ∑ i ∈ Finset.range (d + 1), q.coeff i * t ^ i = 0 := by
    change q.eval t = 0 at ht
    rw [Polynomial.eval_eq_sum, Polynomial.sum] at ht
    rw [← Finset.sum_subset sub]
    · exact ht
    · intro i _ hi
      have h : q.coeff i = 0 := by simpa [Polynomial.mem_support_iff] using hi
      rw [h, zero_mul]
  rw [Finset.sum_range_succ, add_comm, ← Fin.sum_univ_eq_sum_range] at e
  apply mul_left_cancel₀ nz
  rw [Finset.mul_sum, eq_neg_of_add_eq_zero_left e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, mul_div_cancel₀ _ nz, neg_mul]

/-- A single compact interval controls all roots over an open neighborhood,
including on the frontier, for nonzero constant-degree specializations. -/
theorem local_uniform_root_bound {X : Type} [TopologicalSpace X]
    (p : X → Polynomial ℝ) (c : ∀ i, Continuous fun x => (p x).coeff i)
    (nz : ∀ x, p x ≠ 0) {d : ℕ} (hd : ∀ x, (p x).natDegree = d) (x : X) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ K : Set ℝ, IsCompact K ∧
      ∀ y ∈ W, ∀ t, (p y).IsRoot t → t ∈ K := by
  let a := fun (i : Fin d) y => -(p y).coeff i.val / (p y).coeff d
  have ca (i : Fin d) : Continuous (a i) := by
    refine (c i.val).neg.div (c d) fun y => ?_
    rw [← hd y, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (nz y)
  let b := fun y => 1 + ∑ i : Fin d, |a i y|
  have cb : Continuous b := by unfold b; fun_prop
  let r := b x + 1
  refine ⟨{y | b y < r}, isOpen_lt cb continuous_const, show b x < r from lt_add_one (b x),
    Icc (-r) r, isCompact_Icc, fun y hy t ht => ?_⟩
  have h : |t| ≤ b y := section_root_bound (fun i => a i y)
    (normalized_root_eq (nz y) (hd y) ht)
  exact abs_le.mp (h.trans (show b y < r from hy).le)

variable {n : ℕ}

/-- Replace the first spatial column by v. The remaining spatial columns
stay fixed, and the final real parameter is carried along unchanged. -/
def spatialChart (v : Fin (n + 1) → ℝ) (hv : v 0 ≠ 0) :
    (ℝ × (Fin n → ℝ)) × ℝ ≃ₜ (Fin (n + 1) → ℝ) × ℝ where
  toFun z := (fun i => (Fin.cons (0 : ℝ) z.1.2 : Fin (n + 1) → ℝ) i + v i * z.1.1, z.2)
  invFun z := ((z.1 0 / v 0, fun i => z.1 i.succ - v i.succ * (z.1 0 / v 0)), z.2)
  left_inv := by
    rintro ⟨⟨s, x⟩, t⟩
    simp [hv, mul_comm (v 0) s]
  right_inv := by
    rintro ⟨y, t⟩
    apply Prod.ext
    · funext i
      cases i using Fin.cases with
      | zero => simp [mul_div_cancel₀ _ hv]
      | succ i => simp
    · rfl
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; fun_prop
    | succ i => simp only [Fin.cons_succ]; fun_prop
  continuous_invFun := by fun_prop

/-- Evaluation of a line restriction gives exactly the original sign
polynomial at the corresponding point of the parameter-preserving chart. -/
theorem spatialChart_eval (v : Fin (n + 1) → ℝ) (hv : v 0 ≠ 0)
    (p : MvPolynomial (Fin (n + 1)) (Polynomial ℝ)) (x : Fin n → ℝ) (s t : ℝ) :
    let z := spatialChart v hv ((s, x), t)
    (spatialLine (Polynomial.evalRingHom t) (Fin.cons 0 x) v p).eval s =
      eval₂Hom (Polynomial.evalRingHom z.2) z.1 p := by
  dsimp only
  unfold spatialLine
  change Polynomial.evalRingHom s (eval₂Hom (Polynomial.C.comp (Polynomial.evalRingHom t))
    (fun i => Polynomial.C ((Fin.cons (0 : ℝ) x : Fin (n + 1) → ℝ) i) +
      Polynomial.C (v i) * Polynomial.X) p) = _
  rw [map_eval₂Hom]
  have he : (Polynomial.evalRingHom s).comp (Polynomial.C.comp (Polynomial.evalRingHom t)) =
      Polynomial.evalRingHom t := by
    apply RingHom.ext
    intro a
    simp
  rw [he]
  simp [spatialChart]

/-- Supply the local compactness hypothesis of vertical_cad_extension
directly from constant degree on the chart. -/
theorem vertical_degree_bound {X : Type} [TopologicalSpace X] (U : Set X)
    (f : X → ℝ) (π : X → Fin n → ℝ) (cπ : Continuous π)
    (q : Polynomial (MvPolynomial (Fin n) ℝ)) (nz : ∀ x, specializeVertical q (π x) ≠ 0)
    {d : ℕ} (hd : ∀ x, (specializeVertical q (π x)).natDegree = d)
    (root : ∀ x ∈ U, (specializeVertical q (π x)).IsRoot (f x)) (x : X) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ K : Set ℝ, IsCompact K ∧ MapsTo f (U ∩ W) K := by
  have c (i : ℕ) : Continuous fun y => (specializeVertical q (π y)).coeff i := by
    simp only [specializeVertical, Polynomial.coeff_map, coe_eval₂Hom, eval₂_id]
    exact (continuous_eval (q.coeff i)).comp cπ
  obtain ⟨W, hw, hx, K, hk, h⟩ := local_uniform_root_bound
    (fun y => specializeVertical q (π y)) c nz hd x
  exact ⟨W, hw, hx, K, hk, fun y hy => h y hy.2 _ (root y hy.1)⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.normalized_root_eq
#print axioms KingDimcaExperiment.local_uniform_root_bound
#print axioms KingDimcaExperiment.spatialChart
#print axioms KingDimcaExperiment.spatialChart_eval
#print axioms KingDimcaExperiment.vertical_degree_bound
