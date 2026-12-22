import ClosedSemialgebraicModel

/-!
# Deletion on compact sets

This module supports the finite homology argument for the orbit spaces in §2.1.
-/
noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set Topology TauCeti
variable {σ : Type} [Fintype σ]

theorem bounded_openEmbedding : IsOpenEmbedding (boundedCoordinates σ) := by
  have h : IsOpenEmbedding boundedCoordinate :=
    (show IsOpen {x : ℝ | |x| < 1} from isOpen_lt continuous_abs continuous_const
      ).isOpenEmbedding_subtypeVal.comp boundedCoordinateHomeomorph.isOpenEmbedding
  exact IsOpenEmbedding.piMap (A := fun _ : σ => ℝ) (B := fun _ : σ => ℝ)
    (f := fun _ => boundedCoordinate) (fun _ => h)

theorem envelope_boundary_closed {Y : Set (σ → ℝ)} (hy : IsClosed Y) :
    IsClosed (compactEnvelope σ Y \ boundedImage σ Y) := by
  have ho : IsOpenEmbedding (boundedCoordinates σ) := bounded_openEmbedding
  have he : compactEnvelope σ Y \ boundedImage σ Y =
      compactEnvelope σ Y ∩ (range (boundedCoordinates σ))ᶜ := by
    ext z
    constructor
    · rintro ⟨hz, hn⟩
      refine ⟨hz, ?_⟩
      rintro ⟨x, rfl⟩
      have hx : x ∈ closure Y := by
        rw [ho.isEmbedding.closure_eq_preimage_closure_image]
        exact hz
      exact hn ⟨x, hy.closure_eq ▸ hx, rfl⟩
    · exact fun h => ⟨h.1, fun hz => h.2 (image_subset_range _ _ hz)⟩
  rw [he]
  exact isClosed_closure.inter ho.isOpen_range.isClosed_compl

theorem delete_collapsed {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {B Z : Set X} (hz : IsCompact Z) (hb : B ⊆ Z) {g : X → Y} (hg : ContinuousOn g Z)
    (he : ∀ x ∈ Z, ∀ y ∈ Z, g x = g y ↔ x = y ∨ (x ∈ Z \ B ∧ y ∈ Z \ B))
    (ha : (Z \ B).Nonempty) :
    ∃ p : g '' Z, Nonempty (B ≃ₜ ({p}ᶜ : Set (g '' Z))) := by
  obtain ⟨a, hza, hba⟩ := ha
  let p : g '' Z := ⟨g a, a, hza, rfl⟩
  let W : Set (g '' Z) := {p}ᶜ
  have hm (x : B) : (⟨g x.val, x.val, hb x.property, rfl⟩ : g '' Z) ∈ W := by
    intro h
    have hh : g x.val = g a := congrArg Subtype.val
      (show (⟨g x.val, x.val, hb x.property, rfl⟩ : g '' Z) = p from h)
    rcases (he _ (hb x.property) _ hza).mp hh with hx | hx
    · exact hba (hx ▸ x.property)
    · exact hx.1.2 x.property
  let q : B → W := fun x => ⟨⟨g x.val, x.val, hb x.property, rfl⟩, hm x⟩
  have hq : Continuous q :=
    ((continuousOn_iff_continuous_domRestrict.mp (hg.mono hb)).subtype_mk _).subtype_mk _
  have hi : Function.Injective q := by
    intro x y h
    have hxy : g x.val = g y.val := congrArg (fun z : W => z.val.val) h
    exact Subtype.ext (((he _ (hb x.property) _ (hb y.property)).mp hxy).resolve_right
      (fun h => h.1.2 x.property))
  have hback (y : W) (x : X) (hx : x ∈ Z) (h : g x = y.val.val) : x ∈ B := by
    by_contra hn
    apply y.property
    exact Subtype.ext (h.symm.trans ((he _ hx _ hza).mpr
      (Or.inr ⟨⟨hx, hn⟩, hza, hba⟩)))
  have hs : Function.Surjective q := by
    intro y
    obtain ⟨x, hx, h⟩ := y.val.property
    exact ⟨⟨x, hback y x hx h⟩, Subtype.ext (Subtype.ext h)⟩
  have hc : IsClosedMap q := by
    intro D hd
    obtain ⟨F, hf, rfl⟩ := IsInducing.subtypeVal.isClosed_iff.mp hd
    have hh := ((hz.inter_right hf).image_of_continuousOn (hg.mono inter_subset_left)).isClosed
    have hj : Continuous (fun z : W => z.val.val) :=
      continuous_subtypeVal.comp continuous_subtypeVal
    convert hh.preimage hj using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.val, ⟨hb x.property, hx⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxf⟩, hxy⟩
      exact ⟨⟨x, hback y x hx hxy⟩, hxf, Subtype.ext (Subtype.ext hxy)⟩
  have hq' : IsClosedEmbedding q := .of_continuous_injective_isClosedMap hq hi hc
  exact ⟨p, ⟨hq'.toIsEmbedding.toHomeomorphOfSurjective hs⟩⟩

#print axioms KingDimcaExperiment.envelope_boundary_closed
#print axioms KingDimcaExperiment.delete_collapsed

theorem compact_or_punctured_preserving_connectedness {Y : Set (σ → ℝ)} (hy : IsClosed Y)
    (hs : IsSemialgebraic Y) :
    ∃ J : Type, ∃ _ : Fintype J, ∃ Z : Set (J → ℝ), IsCompact Z ∧ IsSemialgebraic Z ∧
      (IsConnected Y → IsConnected Z) ∧
      (Nonempty (Y ≃ₜ Z) ∨ ∃ p : Z, Nonempty (Y ≃ₜ ({p}ᶜ : Set Z))) := by
  let B := boundedImage σ Y
  let Z := compactEnvelope σ Y
  have hb : IsSemialgebraic B := boundedImage_isSemialgebraic σ hs
  have hz : IsSemialgebraic Z := compactEnvelope_isSemialgebraic σ hs
  have hk : IsCompact Z := isCompact_compactEnvelope σ Y
  have hsub : B ⊆ Z := subset_closure
  have hd : IsClosed (Z \ B) := envelope_boundary_closed hy
  have hconn (h : IsConnected Y) : IsConnected Z :=
    (h.image _ (continuous_boundedCoordinates σ).continuousOn).closure
  rcases (Z \ B).eq_empty_or_nonempty with h | h
  · have he : B = Z := Subset.antisymm hsub (sdiff_eq_empty.mp h)
    exact ⟨σ, inferInstance, Z, hk, hz, hconn, Or.inl
      ⟨(boundedSetHomeomorph σ Y).trans (Homeomorph.setCongr he)⟩⟩
  · have ha : IsSemialgebraic (Z \ B) := hz.inter hb.compl
    obtain ⟨g, hg, hc, he⟩ := collapse_coordinates hz ha
      (by rw [hd.closure_eq]; exact inter_subset_right)
    obtain ⟨p, ⟨e⟩⟩ := delete_collapsed hk hsub hc he h
    exact ⟨Unit ⊕ σ, inferInstance, g '' Z, hk.image_of_continuousOn hc,
      hg.isSemialgebraic_image, fun h => (hconn h).image _ hc,
      Or.inr ⟨p, ⟨(boundedSetHomeomorph σ Y).trans e⟩⟩⟩

theorem compact_or_punctured {Y : Set (σ → ℝ)} (hy : IsClosed Y)
    (hs : IsSemialgebraic Y) :
    ∃ J : Type, ∃ _ : Fintype J, ∃ Z : Set (J → ℝ), IsCompact Z ∧ IsSemialgebraic Z ∧
      (Nonempty (Y ≃ₜ Z) ∨ ∃ p : Z, Nonempty (Y ≃ₜ ({p}ᶜ : Set Z))) := by
  obtain ⟨J, hj, Z, hk, hz, _, h⟩ := compact_or_punctured_preserving_connectedness hy hs
  exact ⟨J, hj, Z, hk, hz, h⟩

end KingDimcaExperiment
#print axioms KingDimcaExperiment.compact_or_punctured_preserving_connectedness
#print axioms KingDimcaExperiment.compact_or_punctured
