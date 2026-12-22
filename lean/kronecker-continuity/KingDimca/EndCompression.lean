import NeighborhoodHomology

/-!
# Compression at the ends

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment

open Set KroneckerOrdinarySingularEuler

/-- Paste functions defined on closed subtypes, with agreement on the overlap. -/
theorem paste_closed_maps {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (ha : IsClosed A) (hb : IsClosed B) (hc : ∀ x, x ∈ A ∨ x ∈ B)
    (f : C(A, Y)) (g : C(B, Y)) (he : ∀ x a b, f ⟨x, a⟩ = g ⟨x, b⟩) :
    ∃ u : C(X, Y), (∀ x : A, u x.val = f x) ∧ (∀ x : B, u x.val = g x) := by
  classical
  let u := fun x => if h : x ∈ A then f ⟨x, h⟩ else g ⟨x, (hc x).resolve_left h⟩
  have hf (x : A) : u x.val = f x := by simp [u, x.property]
  have hg (x : B) : u x.val = g x := by
    unfold u
    split
    · exact he _ _ _
    · rfl
  refine ⟨⟨u, ?_⟩, hf, hg⟩
  apply continuous_iff_isClosed.mpr
  intro S hs
  have eq : u ⁻¹' S = Subtype.val '' (f ⁻¹' S) ∪ Subtype.val '' (g ⁻¹' S) := by
    ext x
    constructor
    · intro hx
      rcases hc x with a | b
      · exact Or.inl ⟨⟨x, a⟩, show f ⟨x, a⟩ ∈ S from hf ⟨x, a⟩ ▸ (show u x ∈ S from hx), rfl⟩
      · exact Or.inr ⟨⟨x, b⟩, show g ⟨x, b⟩ ∈ S from hg ⟨x, b⟩ ▸ (show u x ∈ S from hx), rfl⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact show u y.val ∈ S from (hf y).symm ▸ (show f y ∈ S from hy)
      · exact show u y.val ∈ S from (hg y).symm ▸ (show g y ∈ S from hy)
  rw [eq]
  exact (ha.isClosedEmbedding_subtypeVal.isClosedMap _ (hs.preimage f.continuous)).union
    (hb.isClosedEmbedding_subtypeVal.isClosedMap _ (hs.preimage g.continuous))

/-- A product description over the closed upper ray compresses the whole
space into the lower sublevel, fixing that sublevel pointwise. -/
theorem compress_product_end {X F : Type} [TopologicalSpace X] [TopologicalSpace F]
    (h : C(X, ℝ)) (R : ℝ) (e : {x : X // R ≤ h x} ≃ₜ F × Ici R)
    (hp : ∀ x, (e x).2.val = h x.val) :
    ∃ c : C(X, X), ContinuousMap.Homotopic c (ContinuousMap.id X) ∧
      (∀ x, h (c x) ≤ R) ∧ (∀ x, h x ≤ R → c x = x) := by
  let A : Set (unitInterval × X) := {z | h z.2 ≤ R}
  let B : Set (unitInterval × X) := {z | R ≤ h z.2}
  have ha : IsClosed A := isClosed_le (h.continuous.comp continuous_snd) continuous_const
  have hb : IsClosed B := isClosed_le continuous_const (h.continuous.comp continuous_snd)
  let y : C(B, {x : X // R ≤ h x}) :=
    ⟨fun z => ⟨z.val.2, z.property⟩, (continuous_snd.comp continuous_subtypeVal).subtype_mk _⟩
  let t : C(B, Ici R) :=
    ⟨fun z => ⟨R + z.val.1.val * (h (y z).val - R),
      le_add_of_nonneg_right (mul_nonneg z.val.1.property.1 (sub_nonneg.mpr (y z).property))⟩,
      by fun_prop⟩
  let g : C(B, X) := ⟨fun z => (e.symm ((e (y z)).1, t z)).val, by fun_prop⟩
  have fixedAtLevel (z : B) (ht : (t z).val = h (y z).val) : g z = z.val.2 := by
    have eq : t z = (e (y z)).2 := Subtype.ext (ht.trans (hp _).symm)
    change (e.symm ((e (y z)).1, t z)).val = _
    have pair : ((e (y z)).1, t z) = e (y z) := Prod.ext rfl eq
    exact congrArg Subtype.val ((congrArg e.symm pair).trans (e.symm_apply_apply _))
  let f : C(A, X) := ⟨fun z => z.val.2, continuous_snd.comp continuous_subtypeVal⟩
  have agree (z : unitInterval × X) (a : z ∈ A) (b : z ∈ B) : f ⟨z, a⟩ = g ⟨z, b⟩ := by
    symm
    apply fixedAtLevel
    have eq : h z.2 = R := le_antisymm a b
    change R + z.1.val * (h z.2 - R) = h z.2
    rw [eq, sub_self, mul_zero, add_zero]
  obtain ⟨H, hA, hB⟩ := paste_closed_maps ha hb (fun z => le_total (h z.2) R) f g agree
  let c : C(X, X) := ⟨fun x => H (0, x), by fun_prop⟩
  have low (x : X) (hx : h x ≤ R) : c x = x := hA ⟨(0, x), hx⟩
  refine ⟨c, ⟨⟨H, fun _ => rfl, ?_⟩⟩, ?_, low⟩
  · intro x
    rcases le_total (h x) R with hx | hx
    · exact hA ⟨(1, x), hx⟩
    · refine (hB ⟨(1, x), hx⟩).trans (fixedAtLevel _ ?_)
      change R + (1 : ℝ) * (h x - R) = h x
      ring
  · intro x
    rcases le_total (h x) R with hx | hx
    · rw [low x hx]
      exact hx
    · let z : B := ⟨(0, x), hx⟩
      have eq : c x = g z := hB z
      rw [eq]
      change h (e.symm ((e (y z)).1, t z)).val ≤ R
      rw [← hp, e.apply_symm_apply]
      change R + (0 : ℝ) * (h x - R) ≤ R
      simp

/-- A height-preserving product at infinity reduces the homology problem to
the closed core. The return map may take values anywhere in Y. -/
theorem closed_product_end_admissible {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [TopologicalSpace F] {Y : Set E}
    (hy : IsClosed Y) (R : ℝ) (e : {x : Y // R ≤ ‖x.val‖} ≃ₜ F × Ici R)
    (hp : ∀ x, (e x).2.val = ‖x.val.val‖)
    {U : Set E} (ho : IsOpen U) (hu : Y ∩ Metric.closedBall 0 R ⊆ U)
    (g : C(U, Y)) (hg : ∀ x : U, x.val ∈ Y ∩ Metric.closedBall 0 R → (g x).val = x.val) :
    Admissible (TopCat.of Y) := by
  let h : C(Y, ℝ) := ⟨fun x => ‖x.val‖, continuous_subtypeVal.norm⟩
  obtain ⟨c, hom, bd, _⟩ := compress_product_end h R e hp
  have hc (x : Y) : (c x).val ∈ Y ∩ Metric.closedBall 0 R :=
    ⟨(c x).property, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact bd x)⟩
  let f : C(Y, U) := ⟨fun x => ⟨(c x).val, hu (hc x)⟩,
    (continuous_subtypeVal.comp c.continuous).subtype_mk _⟩
  have eq : g.comp f = c := ContinuousMap.ext fun x => Subtype.ext (hg (f x) (hc x))
  apply admissible_of_compact_compression (X := TopCat.of Y)
    ((isCompact_closedBall (0 : E) R).inter_left hy) ho hu f hc g
  rw [eq]
  exact hom

end KingDimcaExperiment

#print axioms KingDimcaExperiment.paste_closed_maps
#print axioms KingDimcaExperiment.compress_product_end
#print axioms KingDimcaExperiment.closed_product_end_admissible
