import KroneckerWeistAdjacentPointing

/-! The balance parametrization. The displayed identity for D is kept
denominator-free, including at the zero coefficient of the size variable. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open PowerSeries
variable {d : ℕ}

structure Solution (P : Parameter d) where
  w : Bal
  D : Bal
  E : Bal
  hw : w = X*(C (P.F^(d+1))*(1+C P.q*w)^(d+1))
  hD : D*((1+X)*(1+C P.q*w)^d)^(d+1) = (1+w)^(d+1)
  hE : D*E = 1
  h₀ : constantCoeff E = 1

theorem w_zero (P : Parameter d) (w : Bal)
    (hw : w = X*(C (P.F^(d+1))*(1+C P.q*w)^(d+1))) :
    constantCoeff w = 0 := by
  exact (congrArg (constantCoeff (R:=Time)) hw).trans (by simp)

theorem solution_exists (P : Parameter d) : Nonempty (Solution P) := by
  obtain ⟨w,hw⟩ := P.balance
  have hw₀ := w_zero P w hw
  let A : Bal := ((1+X)*(1+C P.q*w)^d)^(d+1)
  have ha : constantCoeff A = 1 := by simp [A,hw₀]
  obtain ⟨U,hu⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff A) by simp [ha])).exists_right_inv
  let D := (1+w)^(d+1)*U
  have hD : D*A = (1+w)^(d+1) := by
    unfold D
    rw [mul_assoc,mul_comm U A,hu,mul_one]
  have hd : constantCoeff D = 1 := by
    simpa [ha,hw₀] using congrArg (constantCoeff (R:=Time)) hD
  obtain ⟨E,he⟩ := (PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (constantCoeff D) by simp [hd])).exists_right_inv
  exact ⟨⟨w,D,E,hw,hD,he,by simpa [hd] using congrArg (constantCoeff (R:=Time)) he⟩⟩

theorem Solution.linear {P : Parameter d} (S : Solution P) :
    coeff 1 S.D = ((d+1:ℕ) : Time)*expression P := by
  have hw₀ := w_zero P S.w S.hw
  have hw₁ : coeff 1 S.w = P.F^(d+1) := by
    have h := congrArg (coeff 1) S.hw
    rw [coeff_succ_X_mul] at h
    simpa [hw₀] using h
  have hd : constantCoeff S.D = 1 := by
    simpa [S.h₀] using congrArg (constantCoeff (R:=Time)) S.hE
  have h := congrArg (coeff 1) S.hD
  rw [linear_product,hd,linear_power _ (by simp [hw₀]),linear_power _ (by simp [hw₀]),
    linear_product, linear_power _ (by simp [hw₀])] at h
  simp [hw₀,hw₁,coeff_one] at h
  unfold expression
  push_cast
  linear_combination h

end WeistAdjacent
