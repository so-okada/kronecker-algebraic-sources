import KroneckerBLMMRFlagCoboundary

/-!
# The two filtered vector spaces in adapted coordinates

The source is the true arm and the sink is the false arm. The matrix
convention of FlagCoboundary lists the input first. Matrix.toLin' uses
the output as its row index, so the two indices appear in reverse order.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped BigOperators

abbrev Fibre (S : Finset Label) (t : Bool) := ↥(part t S) → ℂ

/-- At step i, a vector is supported on the jumps at or before i. -/
def stepSpace (S : Finset Label) (t : Bool) (i : ℕ) : Submodule ℂ (Fibre S t) where
  carrier := {x | ∀ j : ↥(part t S), i < j.val.2 → x j = 0}
  zero_mem' := by intro j _; rfl
  add_mem' := by
    intro x y hx hy j hj
    rw [Pi.add_apply, hx j hj, hy j hj, add_zero]
  smul_mem' := by
    intro a x hx j hj
    rw [Pi.smul_apply, hx j hj, smul_zero]

variable {m : ℕ} {S T : Finset Label}

theorem mem_stepSpace (t : Bool) (i : ℕ) (x : Fibre S t) :
    x ∈ stepSpace S t i ↔ ∀ j : ↥(part t S), i < j.val.2 → x j = 0 :=
  Iff.rfl

def arrowMap (A : Blocks m S S) (e : Fin m) : Fibre S true →ₗ[ℂ] Fibre S false :=
  let M : Matrix ↥(part false S) ↥(part true S) ℂ := fun j i => A e i j
  Matrix.toLin' M

theorem arrowMap_apply (A : Blocks m S S) (e : Fin m) (x : Fibre S true)
    (j : ↥(part false S)) :
    arrowMap A e x j = ∑ i : ↥(part true S), A e i j * x i := rfl

def filterMap (f : Changes S T) (t : Bool) : Fibre S t →ₗ[ℂ] Fibre T t :=
  let M : Matrix ↥(part t T) ↥(part t S) ℂ := fun j i => changeEntry f i.val j.val
  Matrix.toLin' M

theorem filterMap_apply (f : Changes S T) (t : Bool) (x : Fibre S t)
    (j : ↥(part t T)) :
    filterMap f t x j = ∑ i : ↥(part t S), changeEntry f i.val j.val * x i := rfl

/-- A single column recovers every permitted coefficient on its arm. -/
theorem filterMap_column (f : Changes S T) (t : Bool)
    (i : ↥(part t S)) (j : ↥(part t T)) :
    filterMap f t (fun k => if k = i then 1 else 0) j = changeEntry f i.val j.val := by
  simp [filterMap_apply, mul_ite]

theorem filterMap_zero (f : Changes S T) (h : ∀ t, filterMap f t = 0) :
    f = 0 := by
  funext p
  obtain ⟨⟨i,j⟩,hp⟩ := p
  have hp' : (i,j) ∈ S ×ˢ T ∧ i.1 = j.1 ∧ j.2 ≤ i.2 := Finset.mem_filter.mp hp
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hp'.1
  have hi' : i ∈ part i.1 S := Finset.mem_filter.mpr ⟨hi,rfl⟩
  have hj' : j ∈ part i.1 T := Finset.mem_filter.mpr ⟨hj,hp'.2.1.symm⟩
  have hc := filterMap_column f i.1 ⟨i,hi'⟩ ⟨j,hj'⟩
  rw [h i.1, LinearMap.zero_apply, Pi.zero_apply] at hc
  exact (changeEntry_allowed f hp).symm.trans hc.symm

theorem filterMap_step (f : Changes S T) (t : Bool) (i : ℕ) (x : Fibre S t)
    (hx : x ∈ stepSpace S t i) : filterMap f t x ∈ stepSpace T t i := by
  rw [mem_stepSpace] at hx ⊢
  intro j hj
  rw [filterMap_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : i < k.val.2
  · rw [hx k hk, mul_zero]
  · have hkj : k.val.2 < j.val.2 := lt_of_le_of_lt (le_of_not_gt hk) hj
    rw [changeEntry_zero f (i := k.val) (j := j.val) (Or.inr hkj), zero_mul]

theorem filterMap_commutes (A : Blocks m S S) (C : Blocks m T T)
    (f : Changes S T) (hf : Intertwines A C f) (e : Fin m) (x : Fibre S true) :
    filterMap f false (arrowMap A e x) = arrowMap C e (filterMap f true x) := by
  funext j
  simp only [filterMap_apply, arrowMap_apply, Finset.mul_sum, ← mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, ← Finset.sum_mul, hf e i j]

end BLMMRPrimitive.Flags
end
