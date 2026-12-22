import KroneckerBLMMRFlagSplitModel
import KroneckerBLMMRFlagExtensions

/-!
# Filtered maps and the off-diagonal arrow block

The image of a basis vector at a jump time determines a column of
the change of splitting. Preservation of the filtration forces all
entries past that time to vanish.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped BigOperators

variable {m : ℕ} {S T : Finset Label}

private def columns (f : ∀ t, Fibre S t →ₗ[ℂ] Fibre T t) (p : ↥(allowed S T)) : ℂ :=
  let i := p.val.1
  let j := p.val.2
  have hp : (i,j) ∈ S ×ˢ T ∧ i.1 = j.1 ∧ j.2 ≤ i.2 := Finset.mem_filter.mp p.property
  have hi : i ∈ part i.1 S := Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp.1).1, rfl⟩
  have hj : j ∈ part i.1 T :=
    Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp.1).2, hp.2.1.symm⟩
  f i.1 (fun k => if k = ⟨i,hi⟩ then 1 else 0) ⟨j,hj⟩

private theorem columns_apply (f : ∀ t, Fibre S t →ₗ[ℂ] Fibre T t)
    (h : ∀ t k x, x ∈ stepSpace S t k → f t x ∈ stepSpace T t k)
    (t : Bool) (i : ↥(part t S)) (j : ↥(part t T)) :
    changeEntry (columns f) i.val j.val = f t (fun k => if k = i then 1 else 0) j := by
  by_cases hji : j.val.2 ≤ i.val.2
  · obtain ⟨a,ha⟩ := i
    obtain ⟨b,hb⟩ := j
    have ea : a.1 = t := (Finset.mem_filter.mp ha).2
    have eb : b.1 = t := (Finset.mem_filter.mp hb).2
    have hp : (a,b) ∈ allowed S T :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1⟩, ea.trans eb.symm, hji⟩
    subst ea
    exact changeEntry_allowed (columns f) hp
  · have hlt := lt_of_not_ge hji
    rw [changeEntry_zero (columns f) (i := i.val) (j := j.val) (Or.inr hlt)]
    have hx : (fun k => if k = i then (1 : ℂ) else 0) ∈ stepSpace S t i.val.2 := by
      rw [mem_stepSpace]
      intro k hk
      have hne : k ≠ i := by
        intro e
        subst k
        exact (lt_irrefl _) hk
      exact ite_eq_right hne
    exact ((mem_stepSpace t _ _).mp (h t _ _ hx) j hlt).symm

/-- A pair of filtration-preserving maps is represented by the allowed entries. -/
theorem exists_change (f : ∀ t, Fibre S t →ₗ[ℂ] Fibre T t)
    (h : ∀ t k x, x ∈ stepSpace S t k → f t x ∈ stepSpace T t k) :
    ∃ z : Changes S T, ∀ t, filterMap z t = f t := by
  refine ⟨columns f, ?_⟩
  intro t
  apply LinearMap.ext
  intro x
  let col : ↥(part t S) → Fibre S t := fun i k => if k = i then 1 else 0
  have hc (i : ↥(part t S)) : filterMap (columns f) t (col i) = f t (col i) := by
    funext j
    exact (filterMap_column (columns f) t i j).trans (columns_apply f h t i j)
  have hx : (∑ i : ↥(part t S), x i • col i) = x := by
    funext j
    simp [Finset.sum_apply, col, smul_eq_mul, mul_ite]
  rw [← hx, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, hc]

/-- Evaluating on source columns detects equality of all off-diagonal blocks. -/
theorem offMap_ext {u v : Blocks m S T} (h : ∀ j x, offMap u j x = offMap v j x) :
    u = v := by
  funext j i k
  simpa [offMap_apply, mul_ite] using congrFun (h j (fun l => if l = i then 1 else 0)) k

theorem offMap_sub_smul (u v : Blocks m S T) (c : ℂ) (j : Fin m) (x : Fibre S true) :
    offMap (u - c • v) j x = offMap u j x - c • offMap v j x := by
  funext k
  simp only [offMap_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- A change of splitting contributes the target arrow after the source change
minus the sink change after the source arrow. -/
theorem offMap_coboundary (B : Blocks m S S) (C : Blocks m T T)
    (z : Changes S T) (j : Fin m) (x : Fibre S true) :
    offMap (coboundary B C z) j x =
      arrowMap C j (filterMap z true x) - filterMap z false (arrowMap B j x) := by
  funext k
  simp only [offMap_apply, coboundary_apply, Pi.sub_apply, arrowMap_apply, filterMap_apply,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  refine congrArg₂ (fun a b : ℂ => a - b) ?_ ?_
  · rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

end BLMMRPrimitive.Flags
end
