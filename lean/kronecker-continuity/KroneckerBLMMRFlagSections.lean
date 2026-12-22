import KroneckerBLMMRFlagSliceUnique
import KroneckerBLMMRFlagBaseLifts
import KroneckerBLMMRFlagHausdorff
import KroneckerBLMMRFlagOpen
import KingWalterSection

/-!
# Continuous local representatives on the filtered stable quotient

Use the linear slice through a stable matrix. In a small neighbourhood
the corrected arrow tuple is stable, and the intertwiner is nonzero.
The stable isomorphism criterion and slice separation make the
correction constant on each orbit in that neighbourhood.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags

variable {m : ℕ} {L R : Finset Label} {w : Label → ℚ}

theorem lifts_of_stable {θ : Parameter} {D : Set (Blocks m R R)}
    (hr : R.Nonempty) (hd : IsOpen D) (hs : Saturated D) (hst : ∀ A ∈ D, θ.Stable A) :
    LocalLifts D := by
  let q := Quotient.mk (orbitRel D)
  intro x
  obtain ⟨M,rfl⟩ := (isOpenQuotientMap_orbit hs).surjective x
  let A := M.val
  obtain ⟨F,hF⟩ := tangent_splitting A
  obtain ⟨V,hv,hv0,hsep⟩ := slice_neighborhood hr A (hst A M.property) F hF
  obtain ⟨U,z,hu,hu0,hc,hz0,he⟩ := local_slice_equation A F
  let C := transverse A F
  let B : Set (Blocks m R R) :=
    {v | C v ∈ V} ∩ {v | A + C v ∈ D} ∩ {v | unitChange R + F v ≠ 0}
  have hb : IsOpen B := by
    have h₁ : IsOpen {v | C v ∈ V} := hv.preimage C.continuous
    have h₂ : IsOpen {v | A + C v ∈ D} := hd.preimage (continuous_const.add C.continuous)
    exact (h₁.inter h₂).inter (isOpen_ne_fun (continuous_const.add F.continuous) continuous_const)
  have hb0 : 0 ∈ B := by
    change (C 0 ∈ V ∧ A + C 0 ∈ D) ∧ unitChange R + F 0 ≠ 0
    rw [map_zero,add_zero,map_zero,add_zero]
    exact ⟨⟨hv0,M.property⟩,unitChange_ne hr⟩
  let d : D → Blocks m R R := fun N => N.val - A
  have hd' : Continuous d := continuous_subtypeVal.sub continuous_const
  let W := d ⁻¹' (U ∩ z ⁻¹' B)
  have hw : IsOpen W := (hc.isOpen_inter_preimage hu hb).preimage hd'
  have hm : M ∈ W := by
    change d M ∈ U ∧ z (d M) ∈ B
    rw [show d M = 0 from sub_self A,hz0]
    exact ⟨hu0,hb0⟩
  let k : W → Blocks m R R := fun v => z (d v.val)
  have hk : Continuous k := hc.comp_continuous (hd'.comp continuous_subtypeVal)
    (fun v => v.property.1)
  let s : W → D := fun v => ⟨A + C (k v),v.property.2.1.2⟩
  have hsc : Continuous s := by
    have h : Continuous (fun v : W => A + C (k v)) := continuous_const.add (C.continuous.comp hk)
    exact h.subtype_mk _
  have hq (v : W) : q (s v) = q v.val := by
    apply Quotient.sound
    apply (stable_iso_iff_kernel hr (hst _ (s v).property) (hst _ v.val.property)).mpr
    refine ⟨unitChange R + F (k v),v.property.2.2,(paired_eq_zero _ _ _).mp ?_⟩
    have h := he (d v.val) v.property.1
    rw [show A + d v.val = v.val.val by unfold d; abel] at h
    exact h
  have unique (v u : W) (hp : q v.val = q u.val) : s v = s u := by
    have hi : FilteredIso (s v).val (s u).val :=
      Quotient.exact ((hq v).trans (hp.trans (hq u).symm))
    have eq : C (k v) = C (k u) :=
      hsep (k v) (k u) v.property.2.1.1 u.property.2.1.1
        (hst _ (s v).property) (hst _ (s u).property) hi
    exact Subtype.ext (congrArg (fun z => A + z) eq)
  exact KingWalterExperiment.descend_slice q continuous_quotient_mk'
    (isOpenMap_orbit hs) M W hw hm s hsc hq unique

theorem local_lifts_locus (m : ℕ) (hw : Decreasing L w) (hr : R ∈ family L) (c : ℚ) :
    LocalLifts (locus m w c R) := by
  obtain ⟨θ,hθ⟩ := common_parameter (m := m) hw c (slope w c R)
  apply lifts_of_stable (θ := θ) (mem_family.mp hr).2 (isOpen_locus m hw hr c)
    (saturated_locus m w c R)
  exact fun A hA => (hθ R hr rfl A).mpr hA

end BLMMRPrimitive.Flags
end
