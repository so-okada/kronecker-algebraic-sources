import KroneckerBLMMRFlagInduced
import KroneckerBLMMRFlagLine
import KroneckerBLMMRFlagMixed
import KroneckerBLMMRFlagPure

/-!
# The stable locus before the first wall

The sink alone destabilizes a mixed support. On a single arm the line
at the first jump destabilizes every support with at least two labels.
A singleton admits no proper nonzero pair of subspaces.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {L R : Finset Label} {w : Label → ℚ} {x : ℚ} {m : ℕ}

private theorem sink_pair (A : Blocks m R R) (W : Submodule ℂ (Fibre R false)) :
    ∃ U : Spaces R, Invariant A U ∧ jumps U = jumpSet false R W := by
  let U : Spaces R := fun
    | false => W
    | true => ⊥
  refine ⟨U, ?_, ?_⟩
  · intro e v hv
    change v ∈ (⊥ : Submodule ℂ (Fibre R true)) at hv
    rw [Submodule.mem_bot] at hv
    rw [hv, map_zero]
    exact (U false).zero_mem
  · change jumpSet false R W ∪ jumpSet true R ⊥ = _
    rw [jumpSet_bot, Finset.union_empty]

private theorem destabilizes (A : Blocks m R R) {P Q : Finset Label}
    (hd : Disjoint P Q) (hp : P.Nonempty) (hq : Q.Nonempty) (hu : P ∪ Q = R)
    (hlt : slope w x Q < slope w x P)
    (hex : ∃ U : Spaces R, Invariant A U ∧ jumps U = P) : ¬ SlopeStable w x A := by
  obtain ⟨U,hi,hj⟩ := hex
  have hn : U ≠ ⊥ := by
    intro he
    have hz : jumps (⊥ : Spaces R) = ∅ := by
      change jumpSet false R ⊥ ∪ jumpSet true R ⊥ = ∅
      rw [jumpSet_bot, jumpSet_bot, Finset.empty_union]
    rw [he, hz] at hj
    exact hp.ne_empty hj.symm
  have ht : U ≠ ⊤ := by
    intro he
    rw [he, jumps_top] at hj
    obtain ⟨i,hi'⟩ := hq
    have hir : i ∈ R := by rw [← hu]; exact Finset.mem_union.mpr (.inr hi')
    rw [hj] at hir
    exact Finset.disjoint_left.mp hd hir hi'
  intro hs
  have hh := hs U hi hn ht
  rw [hj] at hh
  exact (not_lt_of_ge hlt.le) ((slope_partition_iff hd hp hq hu).mp hh)

private theorem pure_unstable {t : Bool} (A : Blocks m R R) (hw : Decreasing L w)
    (hr : R ⊆ L) (hc : 1 < R.card) (ho : part (!t) R = ∅) :
    ¬ SlopeStable w x A := by
  have he := parts_union t R
  rw [ho, Finset.empty_union] at he
  have ht (i : Label) (hi : i ∈ R) : i.1 = t := by
    have hm : i ∈ part t R := by rw [he]; exact hi
    exact (Finset.mem_filter.mp hm).2
  obtain ⟨i,hi,_,hlt⟩ := pure_first x hw hr hc ht
  have hd : Disjoint ({i} : Finset Label) (R.erase i) := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hj'
    exact (Finset.mem_erase.mp hj').1 (Finset.mem_singleton.mp hj)
  have hq : (R.erase i).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hi]
    omega
  have hu : ({i} : Finset Label) ∪ R.erase i = R := by
    ext j
    by_cases hji : j = i
    · subst j
      simp [hi]
    · simp [hji]
  apply destabilizes A hd (Finset.singleton_nonempty i) hq hu hlt
  obtain ⟨W, hw'⟩ := exists_line_jump t R i (Finset.mem_filter.mpr ⟨hi, ht i hi⟩)
  cases t with
  | false =>
    obtain ⟨U, hi', hj⟩ := sink_pair A W
    exact ⟨U, hi', hj.trans hw'⟩
  | true =>
    change part false R = ∅ at ho
    let U : Spaces R := fun
      | false => ⊤
      | true => W
    refine ⟨U, ?_, ?_⟩
    · intro e v _
      exact Submodule.mem_top
    · change jumpSet false R ⊤ ∪ jumpSet true R W = {i}
      rw [jumpSet_top, ho, hw', Finset.empty_union]

theorem initial_locus (m : ℕ) (hw : Decreasing L w) (hg : Generic L w)
    (hx : ∀ c ∈ times L w, x < c) (hr : R ⊆ L) (hne : R.Nonempty) :
    locus m w x R = if R.card = 1 then Set.univ else ∅ := by
  by_cases hc : R.card = 1
  · rw [ite_eq_left hc]
    apply Set.eq_univ_of_forall
    intro A
    change SlopeStable w x A
    intro U _ hn hp
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨jumps_subset U, jumps_proper hp⟩)
    have hpos := Finset.card_pos.mpr (jumps_nonempty hn)
    omega
  rw [ite_eq_right hc]
  apply Set.eq_empty_of_forall_notMem
  intro A
  change ¬ SlopeStable w x A
  have hpos := Finset.card_pos.mpr hne
  have hc' : 1 < R.card := by omega
  by_cases hs : (part false R).Nonempty
  · by_cases ht : (part true R).Nonempty
    · have hd : Disjoint (part false R) (part true R) := by
        refine Finset.disjoint_left.mpr ?_
        intro i hi hj
        exact Bool.false_ne_true
          ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
      apply destabilizes A hd hs ht (parts_union true R) (mixed_initial hx hg hr hs ht)
      obtain ⟨U, hi, hj⟩ := sink_pair A ⊤
      exact ⟨U, hi, hj.trans (jumpSet_top false R)⟩
    · exact pure_unstable (t := false) A hw hr hc'
        (by by_contra h; exact ht (Finset.ne_empty_iff_nonempty.mp h))
  · exact pure_unstable (t := true) A hw hr hc'
      (by by_contra h; exact hs (Finset.ne_empty_iff_nonempty.mp h))

end BLMMRPrimitive.Flags
end
