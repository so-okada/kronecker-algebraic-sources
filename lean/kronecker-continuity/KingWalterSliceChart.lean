import KingWalterSection

/-! Quotient charts with an explicit linear transverse space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace KingWalterExperiment
open KroneckerScopedModuli

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
    (M : Representatives D) (F : ArrowCoords D →L[ℂ] VertexSpace D)

include hz in
theorem slice_chart (hF : ∀ v, tangent D M.val (F (tangent D M.val v)) = tangent D M.val v) :
    ∃ (O : Set Y) (W : Set (SliceSpace D M.val F)), IsOpen O ∧ P.project M ∈ O ∧
      IsOpen W ∧ 0 ∈ W ∧ ∃ e : O ≃ₜ W, ∀ x : O, ∃ N : Representatives D,
        P.project N = x.val ∧ repCoords D N = repCoords D M + (e x).val.val := by
  obtain ⟨V, hv, hv0, hsep⟩ := slice_neighborhood D hz M F hF
  obtain ⟨O, ho, hm, r, hr, hp, hs⟩ := section_in_slice D P M F V hv hv0 hsep hz
  let T := SliceSpace D M.val F
  let A := repCoords D M
  let B : Set T := {u | u.val ∈ V} ∩ {u | stableAt D (A + u.val)}
  have hb : IsOpen B := (hv.preimage continuous_subtypeVal).inter
    ((stableCoords_open D).preimage (continuous_const.add continuous_subtypeVal))
  let b : B → Representatives D := fun z => ⟨A + z.val.val, z.property.2⟩
  have hbc : Continuous b := by
    have c : Continuous (fun z : B => A + z.val.val) :=
      continuous_const.add (continuous_subtypeVal.comp continuous_subtypeVal)
    exact c.subtype_mk _
  let q := P.project ∘ b
  have hq : Continuous q := P.quotient.continuous.comp hbc
  let W := Subtype.val '' (q ⁻¹' O)
  have hw : IsOpen W := hb.isOpenMap_subtypeVal _ (ho.preimage hq)
  have hb0 : (0 : T) ∈ B := by
    refine ⟨hv0, ?_⟩
    change stableAt D (A + (0 : ArrowCoords D))
    rw [add_zero]
    exact M.property
  have hz0 : (0 : T) ∈ W := by
    refine ⟨⟨0,hb0⟩, ?_, rfl⟩
    have he : b ⟨0,hb0⟩ = M := Subtype.ext (add_zero A)
    change P.project (b ⟨0,hb0⟩) ∈ O
    rwa [he]
  let u : O → T := fun y => ⟨repCoords D (r y) - A, (hs y).2⟩
  have hu : Continuous u := (((repCoords_continuous D).comp hr).sub continuous_const).subtype_mk _
  have hu' (y : O) : A + (u y).val = repCoords D (r y) := by
    change A + (repCoords D (r y) - A) = _
    abel
  have huw (y : O) : u y ∈ W := by
    have hy : u y ∈ B := by
      refine ⟨(hs y).1, ?_⟩
      change stableAt D (A + (u y).val)
      rw [hu']
      exact (r y).property
    refine ⟨⟨u y, hy⟩, ?_, rfl⟩
    have he : b ⟨u y,hy⟩ = r y := Subtype.ext (hu' y)
    change P.project (b ⟨u y,hy⟩) ∈ O
    rw [he, hp]
    exact y.property
  have hw' (w : W) : w.val ∈ B ∧ ∀ h : w.val ∈ B, q ⟨w.val,h⟩ ∈ O := by
    obtain ⟨v,hv',he⟩ := w.property
    rw [← he]
    exact ⟨v.property, fun _ => hv'⟩
  let j : W → B := fun w => ⟨w.val, (hw' w).1⟩
  let g : W → O := fun w => ⟨q (j w), (hw' w).2 _⟩
  let f : O → W := fun y => ⟨u y,huw y⟩
  have hleft (y : O) : g (f y) = y := by
    have he : b (j (f y)) = r y := Subtype.ext (hu' y)
    apply Subtype.ext
    change P.project (b (j (f y))) = y.val
    rw [he, hp]
  have hright (w : W) : f (g w) = w := by
    obtain ⟨l, hl⟩ := (u (g w)).property
    obtain ⟨k, hk⟩ := w.val.property
    obtain ⟨a, ha⟩ := (P.fibers (r (g w)) (b (j w))).mp (hp (g w))
    apply Subtype.ext
    apply Subtype.ext
    change (u (g w)).val = w.val.val
    refine hl.symm.trans ((hsep l k ?_ ?_ a ?_).trans hk)
    · rw [show transverse D M.val F l = (u (g w)).val from hl]
      exact (hs (g w)).1
    · rw [show transverse D M.val F k = w.val.val from hk]
      exact (j w).property.1
    · rw [show transverse D M.val F l = (u (g w)).val from hl,
        show transverse D M.val F k = w.val.val from hk]
      change basisAction D a (A + (u (g w)).val) = A + w.val.val
      rw [hu']
      exact ha
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  let e : O ≃ₜ W :=
    { toFun := f, invFun := g, left_inv := hleft, right_inv := hright
      continuous_toFun := hu.subtype_mk _
      continuous_invFun := (hq.comp hj).subtype_mk _ }
  exact ⟨O, W, ho, hm, hw, hz0, e, fun y => ⟨r y, hp y, (hu' y).symm⟩⟩

end KingWalterExperiment
