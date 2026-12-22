import KroneckerBLMMRFlagAffine

/-!
# Integral weights for a rational chamber

A common positive denominator clears the weights on every label in L.
On each nonempty subset the resulting sum has the sign of the difference
between its slope and the reference value.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped BigOperators

theorem integral_labels (L : Finset Label) (v : Label → ℚ) :
    ∃ (n : ℕ) (z : Label → ℤ), 0 < n ∧ ∀ j ∈ L, (z j : ℚ) = (n : ℚ) * v j := by
  refine ⟨∏ i ∈ L, (v i).den,
    fun j => (v j).num * ((∏ i ∈ L.erase j, (v i).den : ℕ) : ℤ), ?_, ?_⟩
  · exact Finset.prod_pos (fun i _ => (v i).den_pos)
  · intro j hj
    have hd : ((v j).den : ℚ) ≠ 0 := by exact_mod_cast (v j).den_ne_zero
    have hv : ((v j).num : ℚ) = v j * (v j).den :=
      (div_eq_iff hd).mp (v j).num_div_den
    rw [← Finset.mul_prod_erase L (fun i => (v i).den) hj,
      Int.cast_mul, Int.cast_natCast, Nat.cast_mul, hv]
    ring

theorem slope_integral_sum {L R : Finset Label} {w : Label → ℚ} {c d : ℚ} {n : ℕ}
    {z : Label → ℤ}
    (hz : ∀ j ∈ L, (z j : ℚ) = (n : ℚ) * (w j + (if j.1 then c else 0) - d))
    (hr : R ⊆ L) (hne : R.Nonempty) :
    ((∑ j ∈ R, z j : ℤ) : ℚ) = (n : ℚ) * (slope w c R - d) * R.card := by
  have hshift : (∑ j ∈ R, if j.1 then c else 0) = c * size true R := by
    rw [← Finset.sum_filter]
    simp [size, part, mul_comm]
  rw [Int.cast_sum]
  calc
    _ = ∑ j ∈ R, (n : ℚ) * (w j + (if j.1 then c else 0) - d) :=
      Finset.sum_congr rfl (fun j hj => hz j (hr hj))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        hshift, Finset.sum_const, nsmul_eq_mul, mul_assoc (n : ℚ), sub_mul,
        slope_mul_card w c hne]
      ring

end BLMMRPrimitive.Flags
