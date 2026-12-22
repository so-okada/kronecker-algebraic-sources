import KroneckerBLMMRTowerStep
import KroneckerBLMMRTowerCentral

/-!
# Detecting equality after one flag refinement

Two changes of bases into a common representative determine two lines
in its quotient by the prescribed flag. Stability makes every ambiguity
in the comparison scalar.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

variable {m : ℕ} {R : Finset Label} {K : Cut} {t : Bool} {g f : Gauge R}

theorem Keeps.read_smul (hg : Keeps K g) (x y : Fibre R t) (c : ℂ) :
    readTail K (g t x) = c • readTail K (g t y) ↔
      readTail K x = c • readTail K y := by
  have he := hg.read_eq x (c • y)
  rw [map_smul] at he
  exact he

theorem inter_keeps (hr : R.Nonempty) {A B : Rep m R}
    (h : Inter g A.val B.val) (h' : Inter f A.val B.val) (hf : Keeps K f) :
    Keeps K g := by
  obtain ⟨c,hc,hg⟩ := central_scalar hr B (comp g (inv f)) (h.comp h'.inv)
  intro s k hk x
  have he : g s x = c • f s x := by
    have hl := hg s (f s x)
    simpa only [comp, inv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using hl
  rw [he]
  refine Iff.trans ?_ (hf s k hk x)
  constructor
  · intro hx
    simpa only [inv_smul_smul₀ hc] using (stepSpace R s k).smul_mem c⁻¹ hx
  · exact fun hx => (stepSpace R s k).smul_mem c hx

theorem refinement_eq (hr : R.Nonempty) (i : Rest R K t) (hi : First i)
    {A B C : Rep m R} (hg : Keeps K g) (hf : Keeps K f)
    (ha : Inter g A.val C.val) (hb : Inter f B.val C.val) :
    proj m R (advance K t i.val.val.2) A = proj m R (advance K t i.val.val.2) B ↔
    ∃ c : ℂ, c ≠ 0 ∧ direction i g = c • direction i f := by
  have hp := hb.inv.comp ha
  have hkey : Related (advance K t i.val.val.2) A B ↔
      Keeps (advance K t i.val.val.2) (comp (inv f) g) := by
    constructor
    · rintro ⟨q,hq,hq'⟩
      exact inter_keeps (A := A) (B := B) hr hp hq' hq
    · exact fun h => ⟨_,h,hp⟩
  rw [proj_eq,hkey,keeps_advance_iff i hi (hf.inv.comp hg)]
  apply exists_congr
  intro c
  apply and_congr_right
  intro _
  have e := hf.read_smul (comp (inv f) g t (axis i)) (axis i) c
  rw [read_axis] at e
  simpa only [direction,comp,inv,LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply] using e.symm

end BLMMRPrimitive.Flags.Tower
end
