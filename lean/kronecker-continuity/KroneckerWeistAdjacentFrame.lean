import KroneckerGeneralFrame

/-! The determinant-one frame of the adjacent dimension vector. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open KroneckerDyck KroneckerColoring KroneckerStack KroneckerScopedModuli
open KroneckerFiniteCoefficientIntegration KroneckerAllMPublishedDatum

def alternating (i : ℕ) : Bool := decide (i % 2 = 0)

def count (m n : ℕ) : ℕ :=
  Nat.card {g : Coloring m (n+n) // Connected m (word alternating g) 0}

theorem pair_coord (a j : ℕ) (hj : j ≤ a) :
    coord (a+1) (a+2) (2*j) = j := by
  induction j with
  | zero => simp [coord]
  | succ j ih =>
    rw [show 2*(j+1) = 2*j+1+1 by omega, coord_step (by omega) (by omega),
      coord_step (by omega) (by omega), ih (by omega), ite_eq_left (show j < a+1 by omega),
      ite_eq_right (show ¬ (j+(a+2)<a+1) by omega)]
    omega

theorem frame_shape (a i : ℕ) (hi : i < a+1+(a+1)) :
    pathShape (a+1) (a+2) i = alternating i := by
  obtain ⟨j, hj, rfl | rfl⟩ : ∃ j ≤ a, i = 2*j ∨ i = 2*j+1 :=
    ⟨i/2, by omega, by omega⟩
  · simp [pathShape, alternating, pair_coord a j hj, show j < a+1 by omega]
  · rw [pathShape, coord_step (by omega) (by omega), pair_coord a j hj,
      ite_eq_left (show j < a+1 by omega), decide_eq_false (by omega)]
    exact (decide_eq_false (show ¬ ((2*j+1)%2=0) by omega)).symm

theorem adjacent_frame (G : Geometry) (S : FiniteEnumeration G)
    (m a : ℕ) (hm : 3 ≤ m) (ha : 0 < a) :
    (count m (a+1) : ℤ) = (m : ℤ) * G.euler (datum m a (a+1)) := by
  have h := KroneckerGeneralFrame.finite_frame_identity G S m a (a+1)
    (a+1) (a+2) 1 hm ha (by omega) (by simp) (by omega) (by omega)
    (by push_cast; ring) (by omega)
  rw [KroneckerScopedCanonicalPublishedEuler.euler_comparison,
    show a+(a+1)+1=a+1+(a+1) by omega] at h
  have hw (g : Coloring m (a+1+(a+1))) :
      word (pathShape (a+1) (a+2)) g = word alternating g := by
    unfold word
    congr 1
    funext i
    rw [frame_shape a i.val i.isLt]
  simp_rw [hw] at h
  exact h

end WeistAdjacent
