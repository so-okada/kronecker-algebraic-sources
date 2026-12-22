import KroneckerBLMMRTowerStep

/-!
# Counting remaining flag coordinates

Moving the cut just past the first remaining label removes that label
alone. This counts steps even when the labels on an arm have gaps.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

variable {R : Finset Label} {K : Cut} {t : Bool}

theorem le_advance (i : Rest R K t) : K ≤ advance K t i.val.val.2 := by
  intro s
  by_cases hs : s = t
  · subst s
    have hk : K t ≤ i.val.val.2 := (Finset.mem_filter.mp i.property).2
    rw [advance, Function.update_self]
    exact hk.trans (Nat.le_succ _)
  · simp [advance, hs]

theorem tail_advance (i : Rest R K t) (hi : First i) :
    tail R (advance K t i.val.val.2) t = (tail R K t).erase i.val := by
  ext j
  have hm : j ∈ tail R (advance K t i.val.val.2) t ↔ i.val.val.2 + 1 ≤ j.val.2 := by
    simp [tail, advance]
  rw [hm, Finset.mem_erase]
  constructor
  · intro h
    have hk : K t ≤ i.val.val.2 := (Finset.mem_filter.mp i.property).2
    have hlt : i.val.val.2 < j.val.2 := h
    refine ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.trans hlt.le⟩⟩
    intro he
    rw [he] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨hne, hj⟩
    change i.val.val.2 < j.val.2
    apply lt_of_le_of_ne (hi ⟨j, hj⟩)
    intro he
    have ei : i.val.val.1 = t := (Finset.mem_filter.mp i.val.property).2
    have ej : j.val.1 = t := (Finset.mem_filter.mp j.property).2
    exact hne (Subtype.ext (Prod.ext (ej.trans ei.symm) he.symm))

theorem card_advance (i : Rest R K t) (hi : First i) :
    (tail R (advance K t i.val.val.2) t).card + 1 = (tail R K t).card := by
  have hp : 0 < (tail R K t).card := Finset.card_pos.mpr ⟨i.val, i.property⟩
  rw [tail_advance i hi, Finset.card_erase_of_mem i.property]
  omega

theorem tail_other (i : Rest R K t) {s : Bool} (hs : s ≠ t) :
    tail R (advance K t i.val.val.2) s = tail R K s := by
  simp [tail, advance, hs]

theorem exists_first (h : (tail R K t).Nonempty) : ∃ i : Rest R K t, First i := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (tail R K t) (fun k => k.val.2) h
  exact ⟨⟨j, hj⟩, fun i => hmin i.val i.property⟩

theorem tail_zero (R : Finset Label) (t : Bool) : (tail R 0 t).card = size t R := by
  simp [tail, size]

end BLMMRPrimitive.Flags.Tower
