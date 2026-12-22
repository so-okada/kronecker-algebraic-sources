import KroneckerRWTubeEuler
import KroneckerRWCommonCore
import KroneckerRWCyclicFree

/-! The ordinary Euler congruence for a closed semialgebraic model
preserved by a prime cyclic permutation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TorusLocalization.Cyclic
open Set TauCeti Metric KingDimcaExperiment KroneckerOrdinarySingularEuler
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {K : Set (E p J)}

def step (p : ℕ) (J : Type) (z : ZMod p × J) := (z.1 + 1,z.2)

theorem norm_shift (a : ZMod p) (x : E p J) : ‖shift a x‖ = ‖x‖ := by
  have le (c : ZMod p) (y : E p J) : ‖shift c y‖ ≤ ‖y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm y (i.1+c,i.2)
  exact le_antisymm (le a x) (by simpa [shift_add] using le (-a) (shift a x))

theorem gap_shift (a : ZMod p) (x : E p J) :
    gap (step p J) (shift a x) = gap (step p J) x := by
  change dist (shift a x) (shift 1 (shift a x)) = dist x (shift 1 x)
  rw [shift_add,add_comm,← shift_add,dist_eq_norm,dist_eq_norm]
  exact norm_shift a (x - shift 1 x)

theorem gap_ne (x : E p J) : 0 < gap (step p J) x ↔ shift 1 x ≠ x :=
  dist_pos.trans ne_comm

theorem compact_congruence (hk : IsCompact K) (hs : IsSemialgebraic K) (hi : Invariant K)
    {m n : ℤ} (hm : HasEuler K m) (hn : HasEuler (zeroSet (step p J) K) n) :
    (p : ℤ) ∣ m - n := by
  let r := step p J
  obtain ⟨b,hb,⟨e⟩⟩ := small_tube r hk hs
  let U := {x | gap r x < b⁻¹}
  let V := {x | 0 < gap r x}
  have hu : IsOpen U := isOpen_lt (continuous_gap r) continuous_const
  have hv : IsOpen V := isOpen_lt continuous_const (continuous_gap r)
  have sv : IsSemialgebraic V := by
    convert (gap_le_semi r 0).compl using 1
    ext x
    simp [V]
  have iu : Invariant U := fun a x => by simp [U,r,gap_shift]
  have iv : Invariant V := fun a x => by simp [V,r,gap_shift]
  obtain ⟨z,hz⟩ := free_multiple hk.isClosed hs hi hv sv iv
    (fun x hx => (gap_ne x).mp hx.2)
  obtain ⟨y,hy⟩ := free_multiple hk.isClosed hs hi (hu.inter hv)
    ((gap_lt_semi _ _).inter sv) (iu.inter iv) (fun x hx => (gap_ne x).mp hx.2.2)
  have hU : HasEuler (K ∩ U : Set (E p J)) n := HasEuler.homotopy e hn
  have h := KingWalterExperiment.relative_union_euler hu hv hU hz hy
  have he : K ∩ (U ∪ V) = K := by
    apply inter_eq_self_of_subset_left
    intro x _
    exact (lt_or_ge (gap r x) b⁻¹).imp_right (fun h => lt_of_lt_of_le (inv_pos.mpr hb) h)
  rw [he] at h
  refine ⟨z-y,?_⟩
  rw [HasEuler.unique hm h]
  ring

theorem congruence (hc : IsClosed K) (hs : IsSemialgebraic K) (hi : Invariant K)
    {m n : ℤ} (hm : HasEuler K m) (hn : HasEuler (zeroSet (step p J) K) n) :
    (p : ℤ) ∣ m - n := by
  let S := fun i : Bool => if i then zeroSet (step p J) K else K
  have h (i) : IsSemialgebraic (S i) := by
    cases i
    · exact hs
    · exact zeroSet_semi _ hs
  obtain ⟨R,hR⟩ := common_core S h
  obtain ⟨e⟩ := hR false
  obtain ⟨f⟩ := hR true
  have hb : Invariant (closedBall (0 : E p J) R) := by
    intro a x
    simp [mem_closedBall,norm_shift]
  have h1 : HasEuler (K ∩ closedBall 0 R : Set (E p J)) m := HasEuler.homotopy e.symm hm
  have h2 : HasEuler (zeroSet (step p J) K ∩ closedBall 0 R : Set (E p J)) n :=
    HasEuler.homotopy f.symm hn
  have he : zeroSet (step p J) K ∩ closedBall 0 R =
      zeroSet (step p J) (K ∩ closedBall 0 R) := by
    unfold zeroSet
    exact inter_right_comm _ _ _
  rw [he] at h2
  exact compact_congruence ((isCompact_closedBall _ _).inter_left hc)
    (semialgebraic_ball_core hs R) (hi.inter hb) h1 h2

end TorusLocalization.Cyclic
