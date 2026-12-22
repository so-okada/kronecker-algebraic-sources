import CellProduct

/-!
# Partition by norm

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti

variable {n : ℕ}

def normLift (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc x ‖x‖

theorem continuous_normLift : Continuous (normLift (n := n)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [normLift, Fin.snoc_last] using (continuous_norm : Continuous fun x : Fin n → ℝ => ‖x‖)
  · simpa only [normLift, Fin.snoc_castSucc] using (continuous_apply j : Continuous fun x : Fin n → ℝ => x j)

open MvPolynomial in
theorem normLift_semialgebraic {Y : Set (Fin n → ℝ)} (hs : IsSemialgebraic Y) :
    IsSemialgebraic (normLift '' Y) := by
  let p := fun i : Fin n => (X i.castSucc : MvPolynomial (Fin (n + 1)) ℝ)
  let q := (X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℝ)
  have le := isSemialgebraic_setOf_dist_eval_le p (fun _ => C 0) q
  have lt := isSemialgebraic_setOf_dist_eval_lt p (fun _ => C 0) q
  have eq : normLift '' Y = {z : Fin (n + 1) → ℝ |
      z ∘ Fin.castSucc ∈ Y ∧ ‖z ∘ Fin.castSucc‖ = z (Fin.last n)} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h : normLift x ∘ Fin.castSucc = x := by ext; simp [normLift]
      exact ⟨h.symm ▸ hx, by rw [h]; simp [normLift]⟩
    · rintro ⟨hz, he⟩
      refine ⟨_, hz, ?_⟩
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [normLift, Fin.snoc_last] using he
      · simp [normLift]
  rw [eq]
  convert (hs.preimage_comp Fin.castSucc).inter (le.inter lt.compl) using 1
  ext z
  simp [p, q, Function.comp_def, ← Pi.zero_def, le_antisymm_iff]

/-- A finite disjoint partition with continuous product charts for the norm.
This makes no assertion about continuity across different pieces. -/
theorem connected_norm_partition {Y : Set (Fin n → ℝ)} (hs : IsSemialgebraic Y) :
    ∃ P : Set (Set (Fin n → ℝ)), P.Finite ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Y ∧
      ∀ U ∈ P, ∃ B : Set ℝ, IsConnected B ∧ ∃ F : Type, ∃ _ : TopologicalSpace F,
        ∃ e : U ≃ₜ F × B, ∀ x, (e x).2.val = ‖x.val‖ := by
  obtain ⟨D, hd, hsub⟩ := (normLift_semialgebraic hs).exists_isCAD_subset_or_disjoint
  let L := {E ∈ D | E ⊆ normLift '' Y}
  let P := preimage (normLift (n := n)) '' L
  have hL : L.Finite := hd.finite.subset (sep_subset _ _)
  have hinj : Function.Injective (normLift (n := n)) := by
    intro x y h
    funext i
    simpa only [normLift, Fin.snoc_castSucc] using congrFun h i.castSucc
  refine ⟨P, hL.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨E, he, rfl⟩ _ ⟨D', hd', rfl⟩ hne
    have h := hd.isPartition.pairwiseDisjoint he.1 hd'.1
      (fun h => hne (congrArg (preimage normLift) h))
    exact disjoint_left.mpr fun _ ha hb => disjoint_left.mp h ha hb
  · ext x
    have h : ⋃₀ L = normLift '' Y := hd.sUnion_sep_subset hsub
    constructor
    · rintro ⟨_, ⟨E, he, rfl⟩, hx⟩
      obtain ⟨y, hy, hyx⟩ := he.2 hx
      exact hinj hyx ▸ hy
    · intro hx
      have hm : normLift x ∈ ⋃₀ L := h.symm ▸ mem_image_of_mem normLift hx
      obtain ⟨E, he, hx'⟩ := mem_sUnion.mp hm
      exact ⟨_, ⟨E, he, rfl⟩, hx'⟩
  · rintro _ ⟨E, he, rfl⟩
    obtain ⟨B, F, tF, e, hp⟩ := cad_cell_product hd he.1
    have hc : IsConnected B := by
      let p : (Fin (n + 1) → ℝ) → ℝ := fun z => z (Fin.last n)
      have eq : p '' E = B := by
        ext t
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact (congrArg (fun s => s ∈ B) (hp ⟨z, hz⟩)).mp (e ⟨z, hz⟩).2.property
        · intro ht
          obtain ⟨z, hz⟩ := (hd.isConnected he.1).nonempty
          let w : F × B := ((e ⟨z, hz⟩).1, ⟨t, ht⟩)
          refine ⟨(e.symm w).val, (e.symm w).property, ?_⟩
          exact (hp (e.symm w)).symm.trans
            (congrArg (fun v : F × B => v.2.val) (e.apply_symm_apply w))
      rw [← eq]
      exact (hd.isConnected he.1).image p (continuous_apply _).continuousOn
    have inv (z : E) : normLift (z.val ∘ Fin.castSucc) = z.val := by
      obtain ⟨x, _, hx⟩ := he.2 z.property
      rw [← hx]
      have h : normLift x ∘ Fin.castSucc = x := by ext; simp [normLift]
      rw [h]
    let j : (normLift ⁻¹' E) ≃ₜ E :=
      { toFun := fun x => ⟨normLift x.val, x.property⟩
        invFun := fun z => ⟨z.val ∘ Fin.castSucc, show normLift (z.val ∘ Fin.castSucc) ∈ E from (inv z).symm ▸ z.property⟩
        left_inv := fun x => Subtype.ext (hinj (inv ⟨normLift x.val, x.property⟩))
        right_inv := fun z => Subtype.ext (inv z)
        continuous_toFun := (continuous_normLift.comp continuous_subtypeVal).subtype_mk _
        continuous_invFun := (continuous_pi fun i =>
          (continuous_apply i.castSucc).comp continuous_subtypeVal).subtype_mk _ }
    refine ⟨B, hc, F, tF, j.trans e, fun x => (hp (j x)).trans ?_⟩
    change normLift x.val (Fin.last n) = _
    simp [normLift]

theorem semialgebraic_norm_partition {Y : Set (Fin n → ℝ)} (hs : IsSemialgebraic Y) :
    ∃ P : Set (Set (Fin n → ℝ)), P.Finite ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Y ∧
      ∀ U ∈ P, ∃ B : Set ℝ, ∃ F : Type, ∃ _ : TopologicalSpace F,
        ∃ e : U ≃ₜ F × B, ∀ x, (e x).2.val = ‖x.val‖ := by
  obtain ⟨P, hf, hd, he, hp⟩ := connected_norm_partition hs
  refine ⟨P, hf, hd, he, ?_⟩
  intro U hu
  obtain ⟨B, _, hb⟩ := hp U hu
  exact ⟨B, hb⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.connected_norm_partition

#print axioms KingDimcaExperiment.continuous_normLift
#print axioms KingDimcaExperiment.normLift_semialgebraic
#print axioms KingDimcaExperiment.semialgebraic_norm_partition
