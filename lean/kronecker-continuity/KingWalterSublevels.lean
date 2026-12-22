import KingWalterWeight
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators

/-! The numerical stability inequality for an arbitrary filtration, deduced from
the inequalities for sublevel sets in an adapted basis.

This argument for the stable comparison in §2.1 comes from the project's
King–Walter experiment. Its role in the proof is described in ../REINEKE.md. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerFiniteQuiverHom
open Module

theorem sublevel_sum_nonneg {ι : Type} [Fintype ι] (w p : ι → ℝ)
    (hw : ∑ i, w i = 0) (hc : ∀ a : ℝ, (∑ i, if p i ≤ a then w i else 0) ≤ 0) :
    0 ≤ ∑ i, w i * p i := by
  classical
  let below (c : ℝ) := Finset.univ.filter fun i => p i < c
  let F (c : ℝ) := ∑ i, w i * (min (p i) c - c)
  have aux (n : ℕ) (c : ℝ) (hn : (below c).card = n) : 0 ≤ F c := by
    induction n using Nat.strong_induction_on generalizing c with
    | ind n ih =>
      by_cases h : (below c).Nonempty
      · obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (below c) p h
        have hjc : p j < c := (Finset.mem_filter.mp hj).2
        have ht : below (p j) ⊂ below c := by
          refine ⟨?_, fun hh => ?_⟩
          · intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans hjc⟩
          · exact lt_irrefl _ (Finset.mem_filter.mp (hh hj)).2
        have hi := ih _ ((Finset.card_lt_card ht).trans_eq hn) (p j) rfl
        have he : F c = F (p j) +
            (∑ i, if p i ≤ p j then w i else 0) * (p j - c) := by
          unfold F
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          split
          · rename_i hle
            rw [min_eq_left (hle.trans hjc.le), min_eq_left hle]
            ring
          · rename_i hgt
            have hci : c ≤ p i := by
              by_contra! hlt
              exact hgt (hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
            rw [min_eq_right hci, min_eq_right (hjc.le.trans hci)]
            ring
        rw [he]
        exact add_nonneg hi (mul_nonneg_of_nonpos_of_nonpos (hc (p j)) (sub_nonpos.mpr hjc.le))
      · have ht (i : ι) : c ≤ p i := by
          by_contra! hlt
          exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
        simp [F, fun i => min_eq_right (ht i)]
  rcases isEmpty_or_nonempty ι with he | he
  · simp
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  have h := aux _ (p j) rfl
  have hu (i : ι) : min (p i) (p j) = p i := min_eq_left (hj i (Finset.mem_univ _))
  simpa only [F, hu, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, zero_mul, sub_zero]
    using h

def coordinateSpace {n : ℕ} (S : Finset (Fin n)) : Submodule ℂ (Space n) where
  carrier := {x | ∀ i ∉ S, x i = 0}
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

def coordinateEquiv {n : ℕ} (S : Finset (Fin n)) :
    coordinateSpace S ≃ₗ[ℂ] (S → ℂ) where
  toFun x i := x.val i.val
  invFun y := ⟨fun i => if h : i ∈ S then y ⟨i, h⟩ else 0, fun i hi => dite_eq_right hi⟩
  left_inv := by
    intro x
    apply Subtype.ext
    funext i
    change (if h : i ∈ S then x.val (⟨i,h⟩ : S).val else 0) = x.val i
    split
    · rfl
    · rename_i hi
      exact (x.property i hi).symm
  right_inv := by
    intro y
    funext i
    exact dite_eq_left i.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinate_rank {n : ℕ} (S : Finset (Fin n)) :
    finrank ℂ (coordinateSpace S) = S.card := by
  rw [(coordinateEquiv S).finrank_eq, finrank_pi, Fintype.card_coe]

abbrev Selection (D : Datum) := ∀ v, Finset (Fin (D.dimension v))

def selectedWeight (D : Datum) (S : Selection D) : ℤ :=
  ∑ v, D.weight v * ((S v).card : ℤ)

theorem positive_cut (D : Datum) {M : RepSpace D} (hs : stableAt D M)
    (S : Selection D) (hw : 0 < selectedWeight D S) :
    ∃ a i j, j ∈ S (D.source a) ∧ i ∉ S (D.target a) ∧ M a i j ≠ 0 := by
  classical
  by_contra! h
  let U : Subrep (toRepresentation D.source D.target D.dimension M) :=
    { space := fun v => coordinateSpace (S v)
      invariant := by
        intro a x hx i hi
        change (Matrix.toLin' (M a) x) i = 0
        rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j ∈ S (D.source a)
        · rw [h a i j hj hi, zero_mul]
        · rw [show x j = 0 from hx j hj, mul_zero] }
  have he : weight D.weight U = selectedWeight D S := by
    simp only [weight, selectedWeight, U, coordinate_rank]
  have hn : 0 < size U := by
    by_contra! hz
    have h0 := (size_eq_zero_iff U).mp (Nat.eq_zero_of_le_zero hz)
    have h1 : weight D.weight U = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      rw [h0 v]
      simp
    exact hw.ne (h1.symm.trans he)
  have hp : size U < ∑ v, D.dimension v := by
    have hle (v : D.V) : (S v).card ≤ D.dimension v := by
      simpa using (S v).card_le_univ
    have hne : ∃ v, (S v).card < D.dimension v := by
      by_contra! hge
      have hfull (v : D.V) := le_antisymm (hle v) (hge v)
      apply hw.ne
      unfold selectedWeight
      simp only [hfull]
      exact hs.1.symm
    simp only [size, U, coordinate_rank]
    obtain ⟨v, hv⟩ := hne
    exact Finset.sum_lt_sum (fun u _ => hle u) ⟨v, Finset.mem_univ _, hv⟩
  exact (hs.2 U hn hp).not_ge (he.symm ▸ hw.le : 0 ≤ weight D.weight U)

abbrev Levels (D : Datum) := ∀ v, Fin (D.dimension v) → ℝ

def sublevel (D : Datum) (p : Levels D) (a : ℝ) : Selection D :=
  fun v => Finset.univ.filter fun i => p v i ≤ a

theorem filtration_nonneg (D : Datum) (hb : Balanced D) (p : Levels D)
    (hs : ∀ a, selectedWeight D (sublevel D p a) ≤ 0) :
    0 ≤ ∑ v, (D.weight v : ℝ) * ∑ i, p v i := by
  let I := Σ v, Fin (D.dimension v)
  let w : I → ℝ := fun i => D.weight i.1
  let z : I → ℝ := fun i => p i.1 i.2
  have hw : ∑ i, w i = 0 := by
    unfold I w
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      _ = ∑ v, (D.weight v : ℝ) * D.dimension v := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = 0 := by unfold KroneckerPublishedModuli.Balanced at hb; exact_mod_cast hb
  have hc (a : ℝ) : (∑ i, if z i ≤ a then w i else 0) ≤ 0 := by
    have h := hs a
    unfold selectedWeight sublevel at h
    unfold I z w
    rw [Fintype.sum_sigma]
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc
      _ = ∑ v, (D.weight v : ℝ) * ((sublevel D p a v).card : ℝ) :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ ≤ 0 := by unfold sublevel; exact_mod_cast h
  have h := sublevel_sum_nonneg w z hw hc
  unfold I w z at h
  rw [Fintype.sum_sigma] at h
  simpa only [Finset.mul_sum] using h

end KingWalterExperiment
