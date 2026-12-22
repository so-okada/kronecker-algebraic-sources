import KroneckerWeistAdjacentPolar

/-! The mixed terms of the eliminated polynomial are polar. Its two boundary
polynomials determine the entire forest equation. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open PowerSeries
variable {d n : ℕ} {p f g : Bal}

def Cross (d : ℕ) (p f : Bal) : Prop :=
  ∃ z, Polar d p (d+1) z ∧ f = X*p*z

theorem Cross.sum {I : Type} (s : Finset I) (u : I → Bal)
    (h : ∀ i ∈ s, Cross d p (u i)) : Cross d p (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,polar_zero _ _ _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,ea⟩ := h i (by simp)
    obtain ⟨b,hb,eb⟩ := ih fun j hj => h j (by simp [hj])
    exact ⟨a+b,ha.add hb,by rw [Finset.sum_insert hi,ea,eb,mul_add]⟩

theorem Cross.scale (hf : Cross d p f) (c : Time) : Cross d p (C c*f) := by
  obtain ⟨z,hz,rfl⟩ := hf
  exact ⟨_,hz.scale c,by ring⟩

theorem Polar.raise_pow (hf : Polar d p n f) (j : ℕ) :
    Polar d p (n+j) (p^j*f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [pow_succ',mul_assoc]; exact ih.raise

theorem Polar.pad_pow (hf : Polar d p n f) (j : ℕ) :
    Polar d p (n+j) ((X^d)^j*f) := by
  induction j with
  | zero => simpa using hf
  | succ j ih => rw [pow_succ',mul_assoc]; exact ih.pad

theorem cross_monomial (i j : ℕ) (hi : 0 < i) (hi' : i ≤ d)
    (hj : 0 < j) (hj' : j ≤ d) :
    Cross d p (X^i * (X^d)^(d+1-j) * p^j) := by
  cases i with
  | zero => omega
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      have h := (polar_low (p:=p) (d-j)
        (show dropLow d (X^i) = 0 by rw [drop_monomial,ite_eq_right (by omega)])).raise_pow j
      rw [show d-j+1+j=d+1 by omega] at h
      exact ⟨_,h,by rw [Nat.add_sub_add_right]; ring⟩

def numerator (d : ℕ) (p : Bal) : Bal :=
  ∑ j ∈ Finset.range (d+1), (d+1).choose (j+1) • ((X^d)^(d-j)*p^j)

theorem numerator_eq (d : ℕ) (p : Bal) :
    (X^d+p)^(d+1)-(X^d)^(d+1) = p * numerator d p := by
  rw [add_comm, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, add_sub_cancel_right]
  unfold numerator
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_sub_add_right,nsmul_eq_mul]
  ring

theorem numerator_polar (d : ℕ) (p : Bal) :
    Polar d p d (numerator d p - (X^d)^d * totals (d+1) (transfer d p)) := by
  unfold numerator totals
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Polar.sum
  intro j hj
  have h := (polar_iterate p d j).pad_pow (d-j)
  have hj' := Finset.mem_range.mp hj
  rw [show j+(d-j)=d by omega] at h
  have hh := h.scale (((d+1).choose (j+1)) : Time)
  rw [map_natCast, mul_sub, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)] at hh
  simp only [nsmul_eq_mul]
  convert hh using 1
  ring

/-- Only the restrictions to the two coordinate axes enter the answer. -/
def Kernel (d : ℕ) (p : Bal) (r : Time) : Prop :=
  Cross d p (C r * ((1+X)^(d+1)*(X^d)^(d+1) +
    X^(d+1)*((X^d+p)^(d+1)-(X^d)^(d+1))))

theorem forest_of_kernel (hd : 0 < d) (D E : Bal) (r : Time) (hr : r ≠ 0)
    (he : D*E=1) (h0 : constantCoeff E=1)
    (hk : Kernel d (stepPoly (d+1) D) r) : Forest (d+1) D := by
  let b : Bal := X^d
  let p := stepPoly (d+1) D
  have hp : constantCoeff p ≠ 0 := by
    have h := congrArg (constantCoeff (R := Time)) he
    rw [map_mul,h0,mul_one,map_one] at h
    simp [p,stepPoly,h,X_ne_zero]
  have hpn : p ≠ 0 := fun e => hp (by rw [e,map_zero])
  have hr' : (C r : Bal) ≠ 0 := by
    intro e
    have := congrArg (constantCoeff (R := Time)) e
    simp [hr] at this
  obtain ⟨J,hJ⟩ := X_dvd_iff.mpr (show constantCoeff (E-1) = 0 by simp [h0])
  have eJ : E = 1 + X*J := by rw [← hJ]; ring
  have he' : C X * (1+X)^(d+1) = p*E := by
    unfold p stepPoly
    rw [mul_assoc _ D E, he,mul_one]
  obtain ⟨z,hz,eqz⟩ := hk
  rw [numerator_eq] at eqz
  let T := totals (d+1) (transfer d p)
  have hmain : C r * (E*b^(d+1) + X*C X*b*numerator d p) = X * (C X*z) := by
    apply mul_left_cancel₀ hpn
    have hx := congrArg (fun y : Bal => C X*y) eqz
    change C X * (C r * ((1+X)^(d+1)*b^(d+1) + X^(d+1)*(p*numerator d p))) =
      C X * (X*p*z) at hx
    rw [pow_succ' X d] at hx
    change C X * (C r * ((1+X)^(d+1)*b^(d+1) + X*b*(p*numerator d p))) = _ at hx
    linear_combination hx - C r * b^(d+1) * he'
  have hl : Polar d p (d+1) (b^d*X^(d-1)) := polar_low _
    (by rw [drop_monomial,ite_eq_right (by omega)])
  have hh := (hz.scale X).sub ((hl.add ((numerator_polar d p).pad.scale X)).scale r)
  have eb : b^d * X^(d-1)*X = b^(d+1) := by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hd,pow_succ b d]
  have hreg : C r*(b^(d+1)*(J+C X*T)) =
      C X*z-C r*(b^d*X^(d-1)+C X*(b*(numerator d p-b^d*T))) := by
    apply mul_left_cancel₀ (X_ne_zero (R := Time))
    rw [eJ] at hmain
    linear_combination hmain + C r * eb
  have hh' : Polar d p (d+1) (b^(d+1)*(C r*(J+C X*T))) := by
    rw [mul_left_comm, hreg]
    exact hh
  have ht := (mul_eq_zero.mp (Polar.unique hp hh')).resolve_left hr'
  change J + C X * totals (d+1) (transfer d p) = 0 at ht
  have ht' : J + C X * trees (d+1) D = 0 := ht
  unfold Forest
  rw [eJ] at he
  linear_combination he - X*D*ht'

end WeistAdjacent
