import DerivativeMarks
import WeakThom

/-!
# Marks in families

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set Polynomial

variable {X κ : Type} [TopologicalSpace X]

/-- Choose a member of smallest degree vanishing at the given mark.
Its derivative cannot vanish there as well. -/
theorem simple_member_of_derivative_family [Finite κ] (p : κ → Polynomial ℝ)
    (step : ∀ i, derivative (p i) = 0 ∨ ∃ j, derivative (p i) = p j)
    {t : ℝ} (hit : ∃ i, p i ≠ 0 ∧ (p i).eval t = 0) :
    ∃ i, p i ≠ 0 ∧ ∃ q : Polynomial ℝ, q.eval t ≠ 0 ∧ p i = (Polynomial.X - C t) * q := by
  classical
  let := Fintype.ofFinite κ
  let S := Finset.univ.filter fun i => p i ≠ 0 ∧ (p i).eval t = 0
  have hn : S.Nonempty := by
    obtain ⟨i, h⟩ := hit
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun i => (p i).natDegree) hn
  obtain ⟨nz, hz⟩ := (Finset.mem_filter.mp hi).2
  have nd : derivative (p i) ≠ 0 := by
    intro h
    have e := eq_C_of_derivative_eq_zero h
    rw [e, eval_C] at hz
    exact nz (by rw [e, hz, map_zero])
  have pos : 0 < (p i).natDegree := by
    by_contra! hh
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hh)
    rw [e, eval_C] at hz
    exact nz (by rw [e, hz, map_zero])
  obtain ⟨j, hj⟩ := (step i).resolve_left nd
  have hnext : (derivative (p i)).eval t ≠ 0 := by
    intro h
    have mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hj]; exact ⟨nd, h⟩⟩
    have le := hmin j mem
    rw [← hj] at le
    have := natDegree_derivative_le (p i)
    omega
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr (show IsRoot (p i) t from hz)
  refine ⟨i, nz, q, ?_, hq⟩
  rw [hq, derivative_mul] at hnext
  simpa using hnext

/-- Zero polynomials may occur in the family, provided their status
does not change on the chart. -/
theorem derivative_family_marks [Finite κ] (P : κ → X → Polynomial ℝ)
    (cp : ∀ i, Continuous (fun z : X × ℝ => (P i z.1).eval z.2))
    (step : ∀ i, (∀ x, derivative (P i x) = 0) ∨ ∃ j, ∀ x, derivative (P i x) = P j x)
    (stable : ∀ i x, P i x ≠ 0 → ∀ y, P i y ≠ 0) :
    let G := {z : X × ℝ | ∃ i, P i z.1 ≠ 0 ∧ (P i z.1).eval z.2 = 0}
    IsClosed G ∧ SimpleVerticalZeros G := by
  intro G
  constructor
  · have eq : G = ⋃ i : {i // ∀ x, P i x ≠ 0}, {z : X × ℝ | (P i.val z.1).eval z.2 = 0} := by
      ext z
      constructor
      · rintro ⟨i, hi, h⟩
        exact mem_iUnion.mpr ⟨⟨i, stable i z.1 hi⟩, h⟩
      · intro h
        obtain ⟨i, hi⟩ := mem_iUnion.mp h
        exact ⟨i.val, i.property z.1, hi⟩
    rw [eq]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq (cp i.val) continuous_const
  intro x t h
  have st (i) : derivative (P i x) = 0 ∨ ∃ j, derivative (P i x) = P j x := by
    rcases step i with z | ⟨j, hj⟩
    · exact Or.inl (z x)
    · exact Or.inr ⟨j, hj x⟩
  obtain ⟨i, hi, q, hq, eq⟩ := simple_member_of_derivative_family (fun j => P j x) st (t := t) h
  let f : C(X × ℝ, ℝ) := ⟨fun z => (P i z.1).eval z.2, cp i⟩
  let g : C(ℝ, ℝ) := ⟨fun s => q.eval s, q.continuous⟩
  have val (s : ℝ) : f (x, s) = (s - t) * g s := by
    change (P i x).eval s = (s - t) * q.eval s
    rw [eq, eval_mul, eval_sub, eval_X, eval_C]
  rcases lt_or_gt_of_ne hq with hn | hp
  · refine ⟨-f, fun z hz => ⟨i, stable i x hi z.1, neg_eq_zero.mp (show -f z = 0 from hz)⟩,
      -g, neg_pos.mpr hn, ?_⟩
    intro s
    change -f (x, s) = (s - t) * -g s
    rw [val, mul_neg]
  · exact ⟨f, fun z hz => ⟨i, stable i x hi z.1, hz⟩, g, hp, val⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.simple_member_of_derivative_family
#print axioms KingDimcaExperiment.derivative_family_marks
