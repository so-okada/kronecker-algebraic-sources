import KroneckerReinekeCompactComparison
import KingWalterSliceUnique

/-! Continuous local choices of stable representatives for every quotient presentation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KingDimcaExperiment

theorem descend_slice_with_range {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y)
    (hc : Continuous q) (ho : IsOpenMap q) (x : X) (W : Set X) (hw : IsOpen W) (hx : x ∈ W)
    (f : W → X) (hf : Continuous f) (hp : ∀ z, q (f z) = q z.val)
    (hu : ∀ z w : W, q z.val = q w.val → f z = f w) :
    ∃ U : Set Y, IsOpen U ∧ q x ∈ U ∧ ∃ s : U → X, Continuous s ∧
      (∀ u, q (s u) = u.val) ∧ ∀ u, ∃ w, s u = f w := by
  let U := q '' W
  let p : W → U := fun z => ⟨q z.val, z.val, z.property, rfl⟩
  have hp' : Function.Surjective p := by
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hpo : IsOpenMap p := (ho.comp hw.isOpenMap_subtypeVal).subtype_mk _
  have hpc : Continuous p := (hc.comp continuous_subtypeVal).subtype_mk _
  have hq := hpo.isQuotientMap hpc hp'
  choose j hj using hp'
  refine ⟨U, ho W hw, ⟨x, hx, rfl⟩, f ∘ j, hq.continuous_iff.mpr ?_, fun u => ?_, fun u => ⟨j u, rfl⟩⟩
  · exact hf.congr fun z => hu z (j (p z)) (congrArg Subtype.val (hj (p z)).symm)
  · exact (hp (j u)).trans (congrArg Subtype.val (hj u))

theorem descend_slice {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y)
    (hc : Continuous q) (ho : IsOpenMap q) (x : X) (W : Set X) (hw : IsOpen W) (hx : x ∈ W)
    (f : W → X) (hf : Continuous f) (hp : ∀ z, q (f z) = q z.val)
    (hu : ∀ z w : W, q z.val = q w.val → f z = f w) :
    ∃ U : Set Y, IsOpen U ∧ q x ∈ U ∧ ∃ s : U → X, Continuous s ∧ ∀ u, q (s u) = u.val := by
  obtain ⟨U, hoU, hxU, s, hs, he, _⟩ :=
    descend_slice_with_range q hc ho x W hw hx f hf hp hu
  exact ⟨U, hoU, hxU, s, hs, he⟩

theorem unit_vertex_ne (D : Datum) (hz : Nonzero D) : vertexIdentity D ≠ 0 := by
  obtain ⟨v, hv⟩ := positive_vertex D hz
  exact gauge_vertexMap_nonzero D.dimension ⟨v,hv.ne'⟩ 1

theorem orbit_of_intertwiner (D : Datum) (M N : Representatives D) (f : VertexSpace D)
    (hn : f ≠ 0) (he : pairedComplex D (M.val, N.val) f = 0) :
    orbitRel D.source D.target D.dimension D.weight M N := by
  let φ := morphismOfCommutation D.source D.target D.dimension M.val N.val f he
  have hφ : φ.map ≠ 0 :=
    morphismOfCommutation_nonzero D.source D.target D.dimension M.val N.val f he hn
  exact (complex_orbit_iff_iso D.source D.target D.dimension M.val N.val).mpr
    ⟨KroneckerFiniteQuiverHom.stableIso M.property N.property φ hφ⟩

theorem repCoords_continuous (D : Datum) : Continuous (repCoords D) :=
  continuous_subtypeVal (p := fun M : RepSpace D => stableAt D M)

theorem stableCoords_open (D : Datum) : IsOpen {x : ArrowCoords D | stableAt D x} :=
  isOpen_stableLocus D.source D.target D.dimension D.weight

abbrev SliceSpace (D : Datum) (A : ArrowCoords D) (F : ArrowCoords D →L[ℂ] VertexSpace D) :=
  LinearMap.range (transverse D A F).toLinearMap

theorem section_in_slice (D : Datum) {Y : TopCat.{0}} (P : Presentation D Y)
    (M : Representatives D) (F : ArrowCoords D →L[ℂ] VertexSpace D)
    (V : Set (ArrowCoords D)) (hv : IsOpen V) (hv0 : 0 ∈ V)
    (hsep : ∀ u v, transverse D M.val F u ∈ V → transverse D M.val F v ∈ V →
      ∀ g : BasisChanges D,
        basisAction D g (repCoords D M + transverse D M.val F u) =
          repCoords D M + transverse D M.val F v →
        transverse D M.val F u = transverse D M.val F v)
    (hz : Nonzero D) :
    ∃ O : Set Y, IsOpen O ∧ P.project M ∈ O ∧ ∃ r : O → Representatives D,
      Continuous r ∧ (∀ y, P.project (r y) = y.val) ∧
        ∀ y, repCoords D (r y) - repCoords D M ∈ V ∩ (SliceSpace D M.val F : Set _) := by
  let A := repCoords D M
  obtain ⟨U, z, hu, hu0, hc, hz0, he⟩ := local_slice_equation D A F
  let C := transverse D A F
  let B : Set (ArrowCoords D) :=
    {w | C w ∈ V} ∩ {w | stableAt D (A + C w)} ∩ {w | vertexIdentity D + F w ≠ 0}
  have hb : IsOpen B := by
    have h1 : IsOpen {w | C w ∈ V} := hv.preimage C.continuous
    have h2 : IsOpen {w | stableAt D (A + C w)} :=
      (stableCoords_open D).preimage (continuous_const.add C.continuous)
    exact (h1.inter h2).inter (isOpen_ne_fun (continuous_const.add F.continuous) continuous_const)
  have hb0 : 0 ∈ B := by
    change (C 0 ∈ V ∧ stableAt D (A + C 0)) ∧ vertexIdentity D + F 0 ≠ 0
    rw [map_zero, add_zero, map_zero, add_zero]
    exact ⟨⟨hv0, M.property⟩, unit_vertex_ne D hz⟩
  let d : Representatives D → ArrowCoords D := fun N => repCoords D N - A
  have hd : Continuous d := (repCoords_continuous D).sub continuous_const
  let W := d ⁻¹' (U ∩ z ⁻¹' B)
  have hw : IsOpen W := (hc.isOpen_inter_preimage hu hb).preimage hd
  have hm : M ∈ W := by
    change d M ∈ U ∧ z (d M) ∈ B
    rw [show d M = 0 from sub_self A, hz0]
    exact ⟨hu0, hb0⟩
  let k : W → ArrowCoords D := fun w => z (d w.val)
  have hk : Continuous k := hc.comp_continuous (hd.comp continuous_subtypeVal)
    (fun w => w.property.1)
  let s : W → Representatives D := fun w => ⟨A + C (k w), w.property.2.1.2⟩
  have hsc : Continuous s := by
    have h : Continuous (fun w : W => A + C (k w)) := continuous_const.add (C.continuous.comp hk)
    exact h.subtype_mk _
  have hs (w : W) : P.project (s w) = P.project w.val := by
    apply (P.fibers _ _).mpr
    apply orbit_of_intertwiner D (s w) w.val (vertexIdentity D + F (k w)) w.property.2.2
    have h := he (d w.val) w.property.1
    rw [show A + d w.val = repCoords D w.val by unfold d; abel] at h
    exact h
  have unique (v w : W) (hp : P.project v.val = P.project w.val) : s v = s w := by
    obtain ⟨g, hg⟩ := (P.fibers (s v) (s w)).mp ((hs v).trans (hp.trans (hs w).symm))
    have h : C (k v) = C (k w) := hsep _ _ v.property.2.1.1 w.property.2.1.1 g hg
    exact Subtype.ext (congrArg (fun x => A + x) h)
  obtain ⟨O, ho, hmO, r, hr, hp, hwit⟩ :=
    descend_slice_with_range P.project P.quotient.continuous (Reineke.presentation_open D P)
      M W hw hm s hsc hs unique
  refine ⟨O, ho, hmO, r, hr, hp, fun y => ?_⟩
  obtain ⟨w, hw'⟩ := hwit y
  rw [hw']
  change A + C (k w) - A ∈ _
  rw [add_sub_cancel_left]
  exact ⟨w.property.2.1.1, k w, rfl⟩

theorem local_representative (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}}
    (P : Presentation D Y) (y : Y) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : U → Representatives D,
      Continuous s ∧ ∀ u, P.project (s u) = u.val := by
  obtain ⟨M, rfl⟩ := P.quotient.surjective y
  obtain ⟨F, hF⟩ := tangent_splitting D M.val
  obtain ⟨V, hv, hv0, hsep⟩ := slice_neighborhood D hz M F hF
  obtain ⟨O, ho, hx, r, hr, hp, _⟩ := section_in_slice D P M F V hv hv0 hsep hz
  exact ⟨O, ho, hx, r, hr, hp⟩

end KingWalterExperiment
