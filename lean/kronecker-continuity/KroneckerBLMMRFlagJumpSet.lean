import KroneckerBLMMRFlagCoordinates
import KroneckerBLMMRFlagRank

/-!
# Jump labels of an induced flag

Cut the coordinate flag immediately before label k. The quotient from
one cut to the next embeds in the k-th coordinate, if that coordinate
exists. A subspace therefore gains at most one dimension at a cut.
Counting these gains recovers every rank of its induced flag.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Module

variable (t : Bool) (S : Finset Label) (U : Submodule ℂ (Fibre S t))

private def beforeStep : ℕ → Submodule ℂ (Fibre S t)
  | 0 => ⊥
  | k+1 => stepSpace S t k

private theorem mem_beforeStep (k : ℕ) (x : Fibre S t) :
    x ∈ beforeStep t S k ↔ ∀ i : ↥(part t S), k ≤ i.val.2 → x i = 0 := by
  cases k with
  | zero =>
    rw [beforeStep, Submodule.mem_bot]
    constructor
    · rintro rfl i _
      rfl
    · intro h
      funext i
      exact h i (Nat.zero_le _)
  | succ k => exact mem_stepSpace t k x

private def beforeRank (k : ℕ) : ℕ :=
  finrank ℂ (U ⊓ beforeStep t S k : Submodule ℂ (Fibre S t))

private theorem beforeRank_mono (k : ℕ) : beforeRank t S U k ≤ beforeRank t S U (k+1) := by
  unfold beforeRank
  apply Submodule.finrank_mono
  intro x hx
  refine ⟨hx.1, (mem_beforeStep t S _ x).mpr ?_⟩
  intro i hi
  exact (mem_beforeStep t S k x).mp hx.2 i (by omega)

private theorem rank_gain (k : ℕ) (h : beforeRank t S U k < beforeRank t S U (k+1)) :
    (t,k) ∈ part t S ∧ beforeRank t S U (k+1) = beforeRank t S U k + 1 := by
  have hex : ∃ i : ↥(part t S), i.val.2 = k := by
    by_contra hn
    apply (not_le_of_gt h)
    unfold beforeRank
    apply Submodule.finrank_mono
    intro x hx
    refine ⟨hx.1, (mem_beforeStep t S k x).mpr ?_⟩
    intro i hi
    have hne : i.val.2 ≠ k := fun he => hn ⟨i, he⟩
    exact (mem_beforeStep t S (k+1) x).mp hx.2 i (by omega)
  obtain ⟨j,hj⟩ := hex
  have hjt : j.val.1 = t := (Finset.mem_filter.mp j.property).2
  have he : j.val = (t,k) := Prod.ext hjt hj
  refine ⟨by rw [← he]; exact j.property, ?_⟩
  let f : Fibre S t →ₗ[ℂ] ℂ :=
    { toFun := fun x => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P := U ⊓ beforeStep t S (k+1)
  have hk : LinearMap.ker f ⊓ P ≤ U ⊓ beforeStep t S k := by
    intro x hx
    refine ⟨hx.2.1, (mem_beforeStep t S k x).mpr ?_⟩
    intro i hi
    by_cases hEq : i.val.2 = k
    · have hit : i.val.1 = t := (Finset.mem_filter.mp i.property).2
      have hij : i = j := Subtype.ext ((Prod.ext hit hEq : i.val = (t,k)).trans he.symm)
      rw [hij]
      exact LinearMap.mem_ker.mp hx.1
    · exact (mem_beforeStep t S (k+1) x).mp hx.2.2 i (by omega)
  have hr := filtered_rank f P ⊤ (by intro x _; simp)
  have hk' := Submodule.finrank_mono hk
  have hi : finrank ℂ (LinearMap.range f ⊓ ⊤ : Submodule ℂ ℂ) ≤ 1 := by
    simpa using (LinearMap.range f ⊓ ⊤ : Submodule ℂ ℂ).finrank_le
  have hu : beforeRank t S U (k+1) ≤ beforeRank t S U k + 1 :=
    hr.trans (Nat.add_le_add hk' hi)
  omega

/-- Keep precisely the labels where the dimension of the induced flag increases. -/
def jumpSet : Finset Label :=
  (part t S).filter (fun i => beforeRank t S U i.2 < beforeRank t S U (i.2+1))

theorem jumpSet_subset : jumpSet t S U ⊆ part t S :=
  Finset.filter_subset _ _

/-- A vector whose last nonzero coordinate is i witnesses a jump there. -/
theorem jumpSet_of_last (x : U) (i : ↥(part t S)) (hi : x.val i ≠ 0)
    (hl : ∀ j : ↥(part t S), i.val.2 < j.val.2 → x.val j = 0) :
    i.val ∈ jumpSet t S U := by
  refine Finset.mem_filter.mpr ⟨i.property, ?_⟩
  by_contra hn
  have hle : U ⊓ beforeStep t S i.val.2 ≤ U ⊓ beforeStep t S (i.val.2+1) := by
    intro y hy
    refine ⟨hy.1, (mem_beforeStep t S _ y).mpr ?_⟩
    intro j hj
    exact (mem_beforeStep t S i.val.2 y).mp hy.2 j (by omega)
  have he := Submodule.eq_of_le_of_finrank_le hle (le_of_not_gt hn)
  have hx : x.val ∈ U ⊓ beforeStep t S (i.val.2+1) :=
    ⟨x.property, (mem_beforeStep t S (i.val.2+1) x.val).mpr hl⟩
  rw [← he] at hx
  exact hi ((mem_beforeStep t S i.val.2 x.val).mp hx.2 i le_rfl)

/-- If two consecutive cuts agree on V, they also agree on every subspace of V. -/
theorem jumpSet_mono (t : Bool) (S : Finset Label)
    {U V : Submodule ℂ (Fibre S t)} (h : U ≤ V) : jumpSet t S U ⊆ jumpSet t S V := by
  intro i hi
  obtain ⟨hm, hj⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hm, ?_⟩
  by_contra hn
  have hle : V ⊓ beforeStep t S i.2 ≤ V ⊓ beforeStep t S (i.2+1) := by
    intro x hx
    refine ⟨hx.1, (mem_beforeStep t S _ x).mpr ?_⟩
    intro j hj'
    exact (mem_beforeStep t S i.2 x).mp hx.2 j (by omega)
  have he := Submodule.eq_of_le_of_finrank_le hle (le_of_not_gt hn)
  apply not_le_of_gt hj
  unfold beforeRank
  apply Submodule.finrank_mono
  intro x hx
  have hv : x ∈ V ⊓ beforeStep t S (i.2+1) := ⟨h hx.1, hx.2⟩
  rw [← he] at hv
  exact ⟨hx.1, hv.2⟩

private theorem prefix_count (k : ℕ) :
    ((jumpSet t S U).filter (fun i => i.2 < k)).card = beforeRank t S U k := by
  induction k with
  | zero =>
    have hz : finrank ℂ (U ⊓ beforeStep t S 0 : Submodule ℂ (Fibre S t)) = 0 :=
      Submodule.finrank_eq_zero.mpr (inf_eq_right.mpr (show beforeStep t S 0 ≤ U from bot_le))
    rw [beforeRank, hz]
    simp
  | succ k ih =>
    by_cases hg : beforeRank t S U k < beforeRank t S U (k+1)
    · obtain ⟨hm,he⟩ := rank_gain t S U k hg
      have ht : (t,k) ∈ jumpSet t S U := Finset.mem_filter.mpr ⟨hm,hg⟩
      have hi : (jumpSet t S U).filter (fun i => i.2 < k+1) =
          insert (t,k) ((jumpSet t S U).filter (fun i => i.2 < k)) := by
        ext i
        rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro ⟨hu,hk⟩
          by_cases hlt : i.2 < k
          · exact .inr ⟨hu,hlt⟩
          have hit : i.1 = t := (Finset.mem_filter.mp (jumpSet_subset t S U hu)).2
          exact .inl (Prod.ext hit (show i.2 = k by omega))
        · rintro (rfl | ⟨hu,hk⟩)
          · exact ⟨ht, Nat.lt_succ_self k⟩
          · exact ⟨hu, by omega⟩
      have hn : (t,k) ∉ (jumpSet t S U).filter (fun i => i.2 < k) := by simp
      rw [hi, Finset.card_insert_of_notMem hn, ih, he]
    · have he := le_antisymm (beforeRank_mono t S U k) (le_of_not_gt hg)
      have hi : (jumpSet t S U).filter (fun i => i.2 < k+1) =
          (jumpSet t S U).filter (fun i => i.2 < k) := by
        ext i
        rw [Finset.mem_filter, Finset.mem_filter]
        constructor
        · rintro ⟨hu,hk⟩
          have hj : beforeRank t S U i.2 < beforeRank t S U (i.2+1) :=
            (Finset.mem_filter.mp hu).2
          have hne : i.2 ≠ k := by
            intro hEq
            rw [hEq] at hj
            exact hg hj
          exact ⟨hu, by omega⟩
        · rintro ⟨hu,hk⟩
          exact ⟨hu, by omega⟩
      rw [hi, ih, he]

theorem jumpSet_step (n : ℕ) :
    ((jumpSet t S U).filter (fun i => i.2 ≤ n)).card =
      finrank ℂ (U ⊓ stepSpace S t n : Submodule ℂ (Fibre S t)) := by
  have he : (jumpSet t S U).filter (fun i => i.2 ≤ n) =
      (jumpSet t S U).filter (fun i => i.2 < n+1) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter, Nat.lt_succ_iff]
  rw [he]
  exact prefix_count t S U (n+1)

theorem jumpSet_card : (jumpSet t S U).card = finrank ℂ U := by
  let n := (part t S).sup (fun i => i.2)
  have hb (i : Label) (hi : i ∈ part t S) : i.2 ≤ n :=
    Finset.le_sup (f := fun j : Label => j.2) hi
  have hfull : stepSpace S t n = ⊤ := by
    apply top_unique
    intro x _
    rw [mem_stepSpace]
    intro i hi
    exact (not_lt_of_ge (hb i.val i.property) hi).elim
  have hall : (jumpSet t S U).filter (fun i => i.2 ≤ n) = jumpSet t S U := by
    ext i
    rw [Finset.mem_filter]
    exact ⟨And.left, fun hi => ⟨hi, hb i (jumpSet_subset t S U hi)⟩⟩
  have he : (U ⊓ stepSpace S t n : Submodule ℂ (Fibre S t)) = U :=
    inf_eq_left.mpr (by rw [hfull]; exact le_top)
  have hs := jumpSet_step t S U n
  rw [hall, he] at hs
  exact hs

theorem exists_jump_set :
    ∃ R : Finset Label, R ⊆ part t S ∧ R.card = finrank ℂ U ∧
      ∀ n : ℕ, (R.filter (fun i => i.2 ≤ n)).card =
        finrank ℂ (U ⊓ stepSpace S t n : Submodule ℂ (Fibre S t)) :=
  ⟨jumpSet t S U, jumpSet_subset t S U, jumpSet_card t S U, jumpSet_step t S U⟩

end BLMMRPrimitive.Flags
end
