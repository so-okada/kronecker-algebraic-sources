import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Spatial directions

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set MvPolynomial

variable {σ ι : Type} [Fintype ι]

/-- Spatial degree ignores the parameter, which lives in the coefficient ring. -/
theorem spatial_top_ne_zero {p : MvPolynomial σ (Polynomial ℝ)} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  have h : p.support.Nonempty := Finset.ne_empty_iff_nonempty.mp
    (fun e => hp (support_eq_empty.mp e))
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup p.support h
    (fun b => b.sum fun _ e => e)
  have eq : d.degree = p.totalDegree := he.symm
  intro hz
  have hm : d ∈ (homogeneousComponent p.totalDegree p).support := by
    rw [support_homogeneousComponent]
    exact Finset.mem_filter.mpr ⟨hd, eq⟩
  rw [hz, support_zero] at hm
  exact Finset.notMem_empty _ hm

/-- Constant real polynomials already form a large enough grid. -/
theorem real_direction_nonzero {p : MvPolynomial σ (Polynomial ℝ)} (hp : p ≠ 0) :
    ∃ v : σ → ℝ, eval (fun j => Polynomial.C (v j)) p ≠ 0 := by
  classical
  by_contra! hz
  apply hp
  let : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  apply MvPolynomial.funext_set (fun _ => range (Polynomial.C : ℝ → Polynomial ℝ))
    (fun _ => Set.infinite_range_of_injective Polynomial.C_injective)
  intro x hx
  choose v hv using fun j => hx j (mem_univ j)
  have e : (fun j => Polynomial.C (v j)) = x := _root_.funext hv
  rw [← e, hz, map_zero]

/-- Avoid the roots of the product, including the endpoint of the ray. -/
theorem parameter_cutoff {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ b : ℝ, ∀ t ≥ b, p.eval t ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := p.roots.toFinset.finite_toSet.bddAbove
  refine ⟨a + 1, fun t ht he => ?_⟩
  have hm : t ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hp).mpr he)
  exact (not_lt_of_ge (ha hm)) (lt_of_lt_of_le (lt_add_one a) ht)

/-- One transverse direction and one closed upper ray for the entire family.
Zero input polynomials need no restriction on the direction. -/
theorem simultaneous_spatial_direction (j : σ) (P : ι → MvPolynomial σ (Polynomial ℝ)) :
    ∃ (v : σ → ℝ) (b : ℝ), v j ≠ 0 ∧ ∀ i, P i ≠ 0 →
      ∀ t ≥ b, (eval (fun k => Polynomial.C (v k))
        (homogeneousComponent (P i).totalDegree (P i))).eval t ≠ 0 := by
  classical
  let I := Finset.univ.filter fun i => P i ≠ 0
  let H := fun i => homogeneousComponent (P i).totalDegree (P i)
  have hn : (∏ i ∈ I, H i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
    spatial_top_ne_zero (Finset.mem_filter.mp hi).2
  obtain ⟨v, hv⟩ := real_direction_nonzero (mul_ne_zero (X_ne_zero j) hn)
  rw [map_mul, eval_X, map_prod] at hv
  obtain ⟨b, hb⟩ := parameter_cutoff (right_ne_zero_of_mul hv)
  refine ⟨v, b, ?_, fun i hi t ht => ?_⟩
  · intro h
    simp [h] at hv
  · have h := hb t ht
    rw [Polynomial.eval_prod] at h
    exact Finset.prod_ne_zero_iff.mp h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

variable {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]

/-- The degree budget for a monomial survives even if some slopes vanish. -/
theorem affine_power_product (u v : σ → S) (d : σ → ℕ) (I : Finset σ) :
    let q := ∏ i ∈ I, (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X) ^ d i
    q.natDegree ≤ ∑ i ∈ I, d i ∧ q.coeff (∑ i ∈ I, d i) = ∏ i ∈ I, v i ^ d i := by
  classical
  dsimp only
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    let f := Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X
    have hf : f.natDegree ≤ 1 := by
      unfold f
      rw [Polynomial.natDegree_C_add]
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le
    have hd : (f ^ d i).natDegree ≤ d i := by
      apply Polynomial.natDegree_pow_le.trans
      simpa using Nat.mul_le_mul_left (d i) hf
    have hc : (f ^ d i).coeff (d i) = v i ^ d i := by
      simpa [f, Polynomial.coeff_C_mul] using
        (Polynomial.coeff_pow_of_natDegree_le (m := d i) hf)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hd ih.1), by
      rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hd ih.1, hc, ih.2]⟩

/-- Restrict to an affine line after an arbitrary coefficient specialization. -/
def spatialLine (φ : R →+* S) (u v : σ → S) :=
  eval₂Hom (Polynomial.C.comp φ) (fun i => Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X)

/-- At spatial degree the intercept disappears. -/
theorem spatial_line_top (φ : R →+* S) (u v : σ → S) (p : MvPolynomial σ R) :
    (spatialLine φ u v p).natDegree ≤ p.totalDegree ∧
    (spatialLine φ u v p).coeff p.totalDegree =
      eval₂Hom φ v (homogeneousComponent p.totalDegree p) := by
  classical
  have mono (d : σ →₀ ℕ) :
      (spatialLine φ u v (monomial d (p.coeff d))).natDegree ≤ d.degree ∧
      (spatialLine φ u v (monomial d (p.coeff d))).coeff d.degree =
        eval₂Hom φ v (monomial d (p.coeff d)) := by
    obtain ⟨hd, hc⟩ := affine_power_product u v d d.support
    simp only [spatialLine, eval₂Hom_monomial, RingHom.comp_apply, Finsupp.prod,
      Polynomial.coeff_C_mul]
    exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans hd, congrArg (φ (p.coeff d) * ·) hc⟩
  have he := congrArg (spatialLine φ u v) p.as_sum
  rw [map_sum] at he
  rw [he]
  constructor
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (mono d).1.trans (le_totalDegree hd)
  · rw [Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    split
    next h => rw [← h]; exact (mono d).2
    next h =>
      have le : d.degree ≤ p.totalDegree := le_totalDegree hd
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((mono d).1.trans_lt (lt_of_le_of_ne le h))

/-- On a line, nullification is determined by degree as long as the
original polynomial is nonzero. This includes the last constant derivative. -/
theorem line_derivative_profile {q : Polynomial ℝ} (hq : q ≠ 0) (k : ℕ) :
    (Polynomial.derivative^[k] q).natDegree = q.natDegree - k ∧
    (Polynomial.derivative^[k] q = 0 ↔ q.natDegree < k) := by
  induction k with
  | zero => simp [hq]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Polynomial.natDegree_derivative,
      Polynomial.derivative_eq_zero, ih.1]
    omega

/-- A single direction works for all parallel lines, every sufficiently
large parameter and every derivative order, with no restriction on intercept. -/
theorem simultaneous_line_profile (j : σ) (P : ι → MvPolynomial σ (Polynomial ℝ)) :
    ∃ (v : σ → ℝ) (b : ℝ), v j ≠ 0 ∧ ∀ i, P i ≠ 0 →
      ∀ t ≥ b, ∀ (u : σ → ℝ) (k : ℕ),
        let q := spatialLine (Polynomial.evalRingHom t) u v (P i)
        (Polynomial.derivative^[k] q).natDegree = (P i).totalDegree - k ∧
        (Polynomial.derivative^[k] q = 0 ↔ (P i).totalDegree < k) := by
  obtain ⟨v, b, hv, h⟩ := simultaneous_spatial_direction j P
  refine ⟨v, b, hv, fun i hi t ht u k => ?_⟩
  let q := spatialLine (Polynomial.evalRingHom t) u v (P i)
  obtain ⟨hd, hc⟩ := spatial_line_top (Polynomial.evalRingHom t) u v (P i)
  have nz : q.coeff (P i).totalDegree ≠ 0 := by
    unfold q
    rw [hc]
    have hn := h i hi t ht
    change Polynomial.evalRingHom t (eval₂Hom (RingHom.id (Polynomial ℝ))
      (fun l => Polynomial.C (v l)) (homogeneousComponent (P i).totalDegree (P i))) ≠ 0 at hn
    rw [map_eval₂Hom] at hn
    simpa only [RingHom.comp_id, Polynomial.coe_evalRingHom, Polynomial.eval_C] using hn
  have he : q.natDegree = (P i).totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd nz
  have hq : q ≠ 0 := fun e => nz (by rw [e, Polynomial.coeff_zero])
  have result := line_derivative_profile hq k
  rw [he] at result
  exact result

end KingDimcaExperiment

#print axioms KingDimcaExperiment.spatial_top_ne_zero
#print axioms KingDimcaExperiment.real_direction_nonzero
#print axioms KingDimcaExperiment.parameter_cutoff
#print axioms KingDimcaExperiment.simultaneous_spatial_direction
#print axioms KingDimcaExperiment.affine_power_product
#print axioms KingDimcaExperiment.spatialLine
#print axioms KingDimcaExperiment.spatial_line_top
#print axioms KingDimcaExperiment.line_derivative_profile
#print axioms KingDimcaExperiment.simultaneous_line_profile
