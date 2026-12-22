import KroneckerBLMMRTowerCount
import KroneckerBLMMRTowerOrbit

/-!
# Reaching arbitrary cuts by single advances

Advance along one arm while its tail contains a label before the target
cut. The excess cardinality decreases by one. When the next label lies
beyond the target, the remaining gap imposes no extra flag conditions.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

variable {R : Finset Label} {P : Cut → Prop}

private theorem tail_subset {K H : Cut} {t : Bool} (hk : K t ≤ H t) :
    tail R H t ⊆ tail R K t := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.trans (Finset.mem_filter.mp hi).2⟩

private theorem along_arm
    (step : ∀ (K : Cut) (t : Bool) (i : Rest R K t),
      First i → P K → P (advance K t i.val.val.2))
    (H : Cut) (t : Bool) (K : Cut) (hk : K t ≤ H t) (hp : P K) :
    ∃ L : Cut, tail R L t = tail R H t ∧ (∀ s, s ≠ t → L s = K s) ∧ P L := by
  suffices aux : ∀ n : ℕ, ∀ K : Cut,
      (tail R K t).card - (tail R H t).card ≤ n → K t ≤ H t → P K →
      ∃ L : Cut, tail R L t = tail R H t ∧ (∀ s, s ≠ t → L s = K s) ∧ P L from
    aux _ K le_rfl hk hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hn ha pa
    by_cases done_ : ∀ j : Rest R A t, H t ≤ j.val.val.2
    · refine ⟨A, le_antisymm ?_ (tail_subset ha), fun _ _ => rfl, pa⟩
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, done_ ⟨j,hj⟩⟩
    obtain ⟨j,hj⟩ : ∃ j : Rest R A t, j.val.val.2 < H t := by
      by_contra! h
      exact done_ h
    obtain ⟨i,hi⟩ := exists_first (R := R) (K := A) (t := t) ⟨j.val,j.property⟩
    have hnext : advance A t i.val.val.2 t ≤ H t := by
      rw [advance, Function.update_self]
      exact lt_of_le_of_lt (hi j) hj
    have hs := Finset.card_le_card (tail_subset (R := R) hnext)
    have hc := card_advance i hi
    have hlt : (tail R (advance A t i.val.val.2) t).card - (tail R H t).card < n := by
      omega
    obtain ⟨L,hl,ho,pl⟩ := ih _ hlt _ le_rfl hnext (step A t i hi pa)
    refine ⟨L, hl, ?_, pl⟩
    intro s hst
    rw [ho s hst, advance, Function.update_of_ne hst]

theorem along_cuts (start : P 0)
    (step : ∀ (K : Cut) (t : Bool) (i : Rest R K t),
      First i → P K → P (advance K t i.val.val.2))
    (H : Cut) : ∃ K : Cut, (∀ t, tail R K t = tail R H t) ∧ P K := by
  obtain ⟨K,hk,ho,pk⟩ := along_arm step H false 0 (Nat.zero_le _) start
  have hle : K true ≤ H true := by
    rw [ho true (by decide)]
    exact Nat.zero_le _
  obtain ⟨L,hl,hf,pl⟩ := along_arm step H true K hle pk
  refine ⟨L, ?_, pl⟩
  intro t
  cases t
  · rw [← hk]
    simp only [tail, hf false (by decide)]
  · exact hl

private theorem keeps_of_tail {K H : Cut} {g : Gauge R}
    (he : ∀ t, tail R K t = tail R H t) (hg : Keeps K g) : Keeps H g := by
  intro t k hk x
  by_cases h : k < K t
  · exact hg t k h x
  have gap (z : Fibre R t) : z ∈ stepSpace R t k ↔ readTail K z = 0 := by
    rw [mem_stepSpace]
    constructor
    · intro hz
      funext i
      have hi : i.val ∈ tail R H t := by rw [← he t]; exact i.property
      exact hz i.val (hk.trans_le (Finset.mem_filter.mp hi).2)
    · intro hz i hi
      have hm : i ∈ tail R K t :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (le_of_not_gt h).trans hi.le⟩
      exact congrFun hz ⟨i,hm⟩
  rw [gap, gap]
  have hr := hg.read_eq x 0
  rw [map_zero] at hr
  exact hr

private theorem equal_setoids {α : Type} {s t : Setoid α}
    (h : ∀ x y, s.r x y ↔ t.r x y) : s = t := by
  rcases s with ⟨p,hp⟩
  rcases t with ⟨q,hq⟩
  have he : p = q := funext fun x => funext fun y => propext (h x y)
  subst q
  rfl

theorem partial_of_tail (m : ℕ) {R : Finset Label} {K H : Cut}
    (he : ∀ t, tail R K t = tail R H t) : rel m R K = rel m R H := by
  apply equal_setoids
  intro a b
  change Related K a b ↔ Related H a b
  constructor
  · rintro ⟨g,hg,hi⟩
    exact ⟨g, keeps_of_tail he hg, hi⟩
  · rintro ⟨g,hg,hi⟩
    exact ⟨g, keeps_of_tail (fun t => (he t).symm) hg, hi⟩

end BLMMRPrimitive.Flags.Tower
end
