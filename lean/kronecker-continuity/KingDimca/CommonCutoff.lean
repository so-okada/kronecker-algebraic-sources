import NormPartition

/-!
# Choosing a common cutoff

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti

/-- A connected height range either misses or contains a whole upper ray. -/
theorem connected_range_cutoff {B : Set ℝ} (hc : IsConnected B) :
    ∃ r : ℝ, ∀ s ≥ r, s ∈ B → Ici r ⊆ B := by
  by_cases h : BddAbove B
  · obtain ⟨b, hb⟩ := h
    exact ⟨b + 1, fun s hs hmem => False.elim (by linarith [hb hmem])⟩
  obtain ⟨b, hb⟩ := hc.nonempty
  refine ⟨b, fun _ _ _ t ht => ?_⟩
  obtain ⟨u, hu, htu⟩ := not_bddAbove_iff.mp h t
  exact hc.isPreconnected.ordConnected.out hb hu ⟨ht, htu.le⟩

/-- At every level beyond a common cutoff, each surviving piece can
transport all its points to any other height on the ray, continuously
in the point and the new height. Resetting twice forgets the first reset. -/
theorem common_norm_cutoff {n : ℕ} {Y : Set (Fin n → ℝ)} (hs : IsSemialgebraic Y)
    (a : ℝ) :
    ∃ R ≥ a, ∃ P : Set (Set (Fin n → ℝ)), P.Finite ∧ P.PairwiseDisjoint id ∧
      ⋃₀ P = Y ∧ ∀ U ∈ P, (∃ x ∈ U, R ≤ ‖x‖) →
        ∃ f : C(U × Ici R, U), (∀ x t, ‖(f (x, t)).val‖ = t.val) ∧
          (∀ (x : U) (t : Ici R), ‖x.val‖ = t.val → f (x, t) = x) ∧
          ∀ x t s, f (f (x, t), s) = f (x, s) := by
  classical
  obtain ⟨P, hf, hd, he, hp⟩ := connected_norm_partition hs
  let : Fintype P := hf.fintype
  choose B hb data using fun U : P => hp U.val U.property
  choose r hr using fun U : P => connected_range_cutoff (hb U)
  obtain ⟨b, hbound⟩ := (finite_range r).bddAbove
  let R := max a b
  refine ⟨R, le_max_left _ _, P, hf, hd, he, ?_⟩
  rintro U hu ⟨x, hx, hR⟩
  let i : P := ⟨U, hu⟩
  obtain ⟨F, tF, e, hm⟩ := data i
  have hi : r i ≤ R := (hbound (mem_range_self i)).trans (le_max_right _ _)
  have sub : Ici R ⊆ B i := by
    have h : ‖x‖ ∈ B i := (congrArg (fun s => s ∈ B i) (hm ⟨x, hx⟩)).mp (e ⟨x, hx⟩).2.property
    exact fun _ ht => hr i ‖x‖ (hi.trans hR) h (hi.trans ht)
  let j : C(Ici R, B i) := ⟨fun t => ⟨t.val, sub t.property⟩, continuous_subtypeVal.subtype_mk _⟩
  let f : C(U × Ici R, U) := ⟨fun z => e.symm ((e z.1).1, j z.2),
    e.symm.continuous.comp (((e.continuous.comp continuous_fst).fst).prodMk
      (j.continuous.comp continuous_snd))⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro y t
    exact (hm (f (y, t))).symm.trans
      (congrArg (fun v : F × B i => v.2.val) (e.apply_symm_apply ((e y).1, j t)))
  · intro y t ht
    have eq : ((e y).1, j t) = e y := Prod.ext rfl (Subtype.ext (ht.symm.trans (hm y).symm))
    exact (congrArg e.symm eq).trans (e.symm_apply_apply y)
  · intro y t s
    change e.symm ((e (e.symm ((e y).1, j t))).1, j s) = e.symm ((e y).1, j s)
    rw [e.apply_symm_apply]

end KingDimcaExperiment

#print axioms KingDimcaExperiment.connected_range_cutoff
#print axioms KingDimcaExperiment.common_norm_cutoff
