import KroneckerWeistAdjacentBoundaryResultants
import KroneckerWeistAdjacentMixedSylvester

/-! Eliminate the auxiliary balance parameter using two degree-m equations. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace WeistAdjacent
open Polynomial Boundary
local notation "ι" => (PowerSeries.C : Time →+* Bal)
local notation "x" => (PowerSeries.X : Bal)

theorem boundary_identity (d : ℕ) (hd : 0 < d) (q b p r : Bal)
    (hf : x*q*(1+r)^(d+1) = (1-q)^(d+1)*r)
    (hg : b*(r+q)^(d+1) = (1-q)^(d+1)*p*r^d) :
    interior (d+1) (left (d+1) q x) (low 1 (-((1-q)^(d+1))))
      (right (d+1) q b) (low d (-((1-q)^(d+1))*p)) =
    -(factor (d+1) q * ((1+x)^(d+1)*b^(d+1)+x^(d+1)*((b+p)^(d+1)-b^(d+1)))) := by
  let a := -((1-q)^(d+1))
  let c := a*p
  let f := left (d+1) q x
  let g := right (d+1) q b
  have Hf : f.natDegree ≤ d+1 := degree_left _ _ _
  have Hg : g.natDegree ≤ d+1 := degree_right _ _ _
  have H₁ : (low 1 a).natDegree < d+1 := (degree_low _ _).trans_lt (by omega)
  have H₂ : (low d c).natDegree < d+1 := (degree_low _ _).trans_lt (by omega)
  have hz : resultant (f+low 1 a) (g+low d c) (d+1) (d+1) = 0 := by
    apply common_root (by omega) _ _
      (natDegree_add_le_of_degree_le Hf H₁.le) (natDegree_add_le_of_degree_le Hg H₂.le) r
    · simp only [f,a,left,low,eval_add,eval_C,eval_mul,eval_pow,eval_sub,eval_X,pow_one]
      rw [show r - -1 = 1+r by ring]
      linear_combination hf
    · simp only [g,a,c,right,low,eval_add,eval_C,eval_mul,eval_pow,eval_sub,eval_X]
      rw [sub_neg_eq_add]
      linear_combination hg
  have hu : resultant (f+low 1 a) (low d c) (d+1) (d+1) =
      resultant f (low d c) (d+1) (d+1) := by
    rw [resultant_comm, resultant_comm f, low_invariant _ _ _ (by omega)
      (by omega) (by omega) _ _ _ Hf]
  have hv := low_invariant (d+1) 1 d (by omega) hd (by omega) a c g Hg
  have hw : resultant f g (d+1) (d+1) = factor (d+1) q * x^(d+1) * b^(d+1) := by
    have e : low d (-((1-q)^(d+1))*(0:Bal)) = 0 := by
      rw [mul_zero,low,map_zero,zero_mul]
    have t := p_axis d q b x 0
    rw [e, add_zero, add_zero] at t
    exact t
  unfold interior
  rw [hz,hu,hv,resultant_eq_zero_of_lt_lt _ _ _ _ H₁ H₂,
    x_axis,p_axis,hw]
  ring

theorem kernel_of_root (d : ℕ) (hd : 0 < d) (q : Time) (p r : Bal)
    (hf : x*ι q*(1+r)^(d+1) = (1-ι q)^(d+1)*r)
    (hg : x^d*(r+ι q)^(d+1) = (1-ι q)^(d+1)*p*r^d) :
    Kernel d p (factor (d+1) q) := by
  have h := interior_cross d p (left (d+1) q 1) (low 1 (-((1-q)^(d+1))))
    (right (d+1) q 1) (low d (-((1-q)^(d+1))))
  have hl : liftPoly x (left (d+1) q 1) = left (d+1) (ι q) x := by
    simp [liftPoly,left,mul_assoc]
  have hk : liftPoly 1 (low 1 (-((1-q)^(d+1)))) = low 1 (-((1-ι q)^(d+1))) := by
    simp [liftPoly,low]
  have hr : liftPoly (x^d) (right (d+1) q 1) = right (d+1) (ι q) (x^d) := by
    simp [liftPoly,right]
  have hj : liftPoly p (low d (-((1-q)^(d+1)))) = low d (-((1-ι q)^(d+1))*p) := by
    simp [liftPoly,low]
    ring
  rw [hl,hk,hr,hj,boundary_identity d hd _ _ _ _ hf hg] at h
  unfold Kernel
  simpa [Boundary.factor] using h.scale (-1)

end WeistAdjacent
