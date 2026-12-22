import CommonCutoff

/-!
# Assembly along rays

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti

variable {E : Type} [NormedAddCommGroup E]

def normLevel (Y : Set E) (R : ℝ) : Set E := {x | x ∈ Y ∧ ‖x‖ = R}

abbrev normEnd (Y : Set E) (R : ℝ) := {x : Y // R ≤ ‖x.val‖}

/-- Assemble the pieces as a bijection. The source carries the actual
subspace topology of the level times a ray. Continuity on each piece
does not by itself give continuity for this topology. -/
theorem norm_end_coordinates {n : ℕ} {Y : Set (Fin n → ℝ)} (hs : IsSemialgebraic Y)
    (a : ℝ) :
    ∃ R ≥ a, ∃ e : normLevel Y R × Ici R ≃ normEnd Y R,
      (∀ z, ‖(e z).val.val‖ = z.2.val) ∧
      (∀ x, (e (x, ⟨R, mem_Ici.mpr le_rfl⟩)).val.val = x.val) ∧
      ∃ P : Set (Set (Fin n → ℝ)), P.Finite ∧ P.PairwiseDisjoint id ∧ ⋃₀ P = Y ∧
        ∀ U ∈ P, Continuous (fun z : {x : normLevel Y R // x.val ∈ U} × Ici R =>
          e (z.1.val, z.2)) := by
  classical
  obtain ⟨R, ha, P, hf, hd, he, hp⟩ := common_norm_cutoff hs a
  let I := {U : Set (Fin n → ℝ) // U ∈ P ∧ ∃ x ∈ U, R ≤ ‖x‖}
  choose f height fixed twice using fun i : I => hp i.val i.property.1 i.property.2
  have cover (x : normEnd Y R) : ∃ i : I, x.val.val ∈ i.val := by
    have h : x.val.val ∈ ⋃₀ P := he.symm ▸ x.val.property
    obtain ⟨U, hu, hx⟩ := mem_sUnion.mp h
    exact ⟨⟨U, hu, _, hx, x.property⟩, hx⟩
  choose c hc using cover
  have sub (i : I) : i.val ⊆ Y := by
    rw [← he]
    exact fun _ h => mem_sUnion_of_mem h i.property.1
  let g := fun (i : I) (x : i.val) (t : Ici R) =>
    (⟨⟨(f i (x, t)).val, sub i (f i (x, t)).property⟩,
      (mem_Ici.mp t.property).trans (height i x t).symm.le⟩ : normEnd Y R)
  let move := fun (x : normEnd Y R) (t : Ici R) => g (c x) ⟨x.val.val, hc x⟩ t
  have onPiece (x : normEnd Y R) (i : I) (hx : x.val.val ∈ i.val) (t : Ici R) :
      move x t = g i ⟨x.val.val, hx⟩ t := by
    have eq : c x = i := by
      apply Subtype.ext
      by_contra h
      exact disjoint_left.mp (hd (c x).property.1 i.property.1 h) (hc x) hx
    subst i
    rfl
  have ht (x : normEnd Y R) (t : Ici R) : ‖(move x t).val.val‖ = t.val :=
    height (c x) ⟨x.val.val, hc x⟩ t
  have fixAt (x : normEnd Y R) (t : Ici R) (h : ‖x.val.val‖ = t.val) : move x t = x :=
    Subtype.ext (Subtype.ext (congrArg (fun w : (c x).val => w.val) (fixed (c x) ⟨_, hc x⟩ t h)))
  have reset (x : normEnd Y R) (t s : Ici R) : move (move x t) s = move x s := by
    let y : (c x).val := ⟨x.val.val, hc x⟩
    rw [onPiece (move x t) (c x) (f (c x) (y, t)).property s]
    exact Subtype.ext (Subtype.ext (congrArg (fun w : (c x).val => w.val) (twice (c x) y t s)))
  let r : Ici R := ⟨R, mem_Ici.mpr le_rfl⟩
  let inc := fun x : normLevel Y R => (⟨⟨x.val, x.property.1⟩, x.property.2.ge⟩ : normEnd Y R)
  let base := fun x : normEnd Y R =>
    (⟨(move x r).val.val, (move x r).val.property, ht x r⟩ : normLevel Y R)
  let e : normLevel Y R × Ici R ≃ normEnd Y R :=
    { toFun := fun z => move (inc z.1) z.2
      invFun := fun x => (base x, ⟨‖x.val.val‖, x.property⟩)
      left_inv := by
        intro z
        have eq := (reset (inc z.1) z.2 r).trans (fixAt (inc z.1) r z.1.property.2)
        exact Prod.ext (Subtype.ext (congrArg (fun x : normEnd Y R => x.val.val) eq))
          (Subtype.ext (ht (inc z.1) z.2))
      right_inv := fun x => (reset x r ⟨‖x.val.val‖, x.property⟩).trans (fixAt x _ rfl) }
  refine ⟨R, ha, e, fun z => ht (inc z.1) z.2, ?_, P, hf, hd, he, ?_⟩
  · exact fun x => congrArg (fun y : normEnd Y R => y.val.val) (fixAt (inc x) r x.property.2)
  intro U hu
  let A := {x : normLevel Y R // x.val ∈ U}
  by_cases hn : Nonempty A
  · obtain ⟨x⟩ := hn
    let i : I := ⟨U, hu, x.val.val, x.property, x.val.property.2.ge⟩
    let j : A → i.val := fun y => ⟨y.val.val, y.property⟩
    have cj : Continuous j := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    have cg : Continuous (fun z : A × Ici R => g i (j z.1) z.2) := by
      have cf : Continuous (fun z : A × Ici R => f i (j z.1, z.2)) :=
        (f i).continuous.comp ((cj.comp continuous_fst).prodMk continuous_snd)
      exact ((continuous_subtypeVal.comp cf).subtype_mk _).subtype_mk _
    exact cg.congr fun z => (onPiece (inc z.1.val) i z.1.property z.2).symm
  · exact continuous_iff_continuousAt.mpr fun z => (hn ⟨z.1⟩).elim

end KingDimcaExperiment

#print axioms KingDimcaExperiment.norm_end_coordinates
