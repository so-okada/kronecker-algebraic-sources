import KroneckerBLMMRFlagShear

/-!
# The continuous family of commutation equations

For a pair of arrow tuples B and C the operator takes a filtered map f
to the difference f B − C f. This convention gives the negative of
the change of splitting used in the extension space.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {R : Finset Label}

private theorem coboundary_add_pair (B C D E : Blocks m R R) (f : Changes R R) :
    coboundary (B + D) (C + E) f = coboundary B C f + coboundary D E f := by
  funext j i k
  simp only [coboundary_apply, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

private theorem coboundary_smul_pair (a : ℂ) (B C : Blocks m R R) (f : Changes R R) :
    coboundary (a • B) (a • C) f = a • coboundary B C f := by
  funext j i k
  simp only [coboundary_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
  refine congrArg₂ (fun x y : ℂ => x - y) ?_ ?_
  · apply Finset.sum_congr rfl
    intro l _
    exact mul_assoc _ _ _
  · apply Finset.sum_congr rfl
    intro l _
    exact mul_left_comm _ _ _

def paired (m : ℕ) (R : Finset Label) :
    (Blocks m R R × Blocks m R R) →L[ℂ] Changes R R →L[ℂ] Blocks m R R :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p : Blocks m R R × Blocks m R R =>
        LinearMap.toContinuousLinearMap (-coboundary p.1 p.2)
      map_add' := by
        intro p q
        apply ContinuousLinearMap.ext
        intro f
        change -coboundary (p.1 + q.1) (p.2 + q.2) f =
          -coboundary p.1 p.2 f + -coboundary q.1 q.2 f
        rw [coboundary_add_pair, neg_add_rev, add_comm]
      map_smul' := by
        intro a p
        apply ContinuousLinearMap.ext
        intro f
        change -coboundary (a • p.1) (a • p.2) f = a • (-coboundary p.1 p.2 f)
        rw [coboundary_smul_pair, smul_neg] }

theorem paired_apply (B C : Blocks m R R) (f : Changes R R) :
    paired m R (B, C) f = -coboundary B C f := rfl

theorem paired_eq_zero (B C : Blocks m R R) (f : Changes R R) :
    paired m R (B, C) f = 0 ↔ coboundary B C f = 0 := by
  rw [paired_apply, neg_eq_zero]

end BLMMRPrimitive.Flags
end
