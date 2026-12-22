import KroneckerRWGapProduct
import KroneckerRWCompactApproximation

/-! Shrinking a tube while leaving a smaller tube pointwise fixed.
Only positive levels use the product chart, so continuity at the zero
level does not require any extension of that chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace TorusLocalization
open Set KingDimcaExperiment TauCeti
variable {J : Type} [Fintype J] {K : Set (J → ℝ)} (p : J → J)

def gap (x : J → ℝ) := dist x (x ∘ p)

omit [Fintype J] in
theorem continuous_reindex : Continuous (fun x : J → ℝ => x ∘ p) :=
  continuous_pi fun i => continuous_apply (p i)

theorem continuous_gap : Continuous (gap p) := continuous_id.dist (continuous_reindex p)

def tube (K : Set (J → ℝ)) (b : ℝ) := K ∩ {x | gap p x ≤ b⁻¹}
def openTube (K : Set (J → ℝ)) (b : ℝ) := K ∩ {x | gap p x < b⁻¹}
def zeroSet (K : Set (J → ℝ)) := K ∩ {x | gap p x = 0}

variable {b : ℝ} {F : Type} [TopologicalSpace F]

theorem tube_motion (e : annulus K p b⁻¹ ≃ₜ F × Ici b)
    (he : ∀ x, (e x).2.val = (gap p x.val)⁻¹) (δ : ℝ) (hδ : 0 < δ) :
    ∃ H : C(unitInterval × ↥(tube p K b), ↥(tube p K b)),
      (∀ x, H (1,x) = x) ∧ (∀ z, gap p (H z).val ≤ gap p z.2.val) ∧
      (∀ x, gap p (H (0,x)).val ≤ δ) ∧ (∀ x, gap p x.val ≤ δ → H (0,x) = x) := by
  let T := tube p K b
  let A := {z : unitInterval × ↥T | gap p z.2.val ≤ δ}
  let B := {z : unitInterval × ↥T | δ ≤ gap p z.2.val}
  have ch : Continuous (fun z : unitInterval × ↥T => gap p z.2.val) :=
    (continuous_gap p).comp (continuous_subtypeVal.comp continuous_snd)
  have ha : IsClosed A := isClosed_le ch continuous_const
  have hb : IsClosed B := isClosed_le continuous_const ch
  let y := fun z : B => (⟨z.val.2.val,z.val.2.property.1,hδ.trans_le z.property,
    z.val.2.property.2⟩ : annulus K p b⁻¹)
  have cy : Continuous y := by unfold y; fun_prop
  let r := fun z : B => δ + z.val.1.val * (gap p z.val.2.val - δ)
  have cr : Continuous r := by
    exact continuous_const.add ((continuous_subtypeVal.comp
      (continuous_fst.comp continuous_subtypeVal)).mul
        ((ch.comp continuous_subtypeVal).sub continuous_const))
  have lo (z : B) : δ ≤ r z :=
    le_add_of_nonneg_right (mul_nonneg z.val.1.property.1 (sub_nonneg.mpr z.property))
  have hi (z : B) : r z ≤ gap p z.val.2.val := by
    unfold r
    have hm := mul_le_of_le_one_left (sub_nonneg.mpr (show δ ≤ gap p z.val.2.val from z.property))
      z.val.1.property.2
    linarith only [hm]
  have hr (z : B) : b ≤ (r z)⁻¹ :=
    (show b ≤ (e (y z)).2.val from (e (y z)).2.property).trans
      ((he (y z)).le.trans (inv_anti₀ (hδ.trans_le (lo z)) (hi z)))
  let t := fun z : B => (⟨(r z)⁻¹,hr z⟩ : Ici b)
  have ct : Continuous t := (cr.inv₀ (fun z => (hδ.trans_le (lo z)).ne')).subtype_mk _
  let u := fun z : B => e.symm ((e (y z)).1,t z)
  have cu : Continuous u := e.symm.continuous.comp (((e.continuous.comp cy).fst).prodMk ct)
  let g : C(↥B, ↥T) := ⟨fun z => ⟨(u z).val,(u z).property.1,(u z).property.2.2⟩,
    (continuous_subtypeVal.comp cu).subtype_mk _⟩
  have gg (z : B) : gap p (g z).val = r z := by
    have hh := he (u z)
    unfold u at hh
    rw [e.apply_symm_apply] at hh
    exact inv_injective hh.symm
  have fixedLevel (z : B) (h : r z = gap p z.val.2.val) : g z = z.val.2 := by
    have eq : t z = (e (y z)).2 := by
      apply Subtype.ext
      change (r z)⁻¹ = (e (y z)).2.val
      rw [he (y z),h]
    have pair : ((e (y z)).1,t z) = e (y z) := Prod.ext rfl eq
    have heq : u z = y z := (congrArg e.symm pair).trans (e.symm_apply_apply _)
    exact Subtype.ext (congrArg (fun a : annulus K p b⁻¹ => a.val) heq)
  let f : C(↥A, ↥T) := ⟨fun z => z.val.2,continuous_snd.comp continuous_subtypeVal⟩
  have agree (z : unitInterval × ↥T) (a : z ∈ A) (d : z ∈ B) :
      f ⟨z,a⟩ = g ⟨z,d⟩ := by
    symm
    apply fixedLevel
    have eq : gap p z.2.val = δ := le_antisymm a d
    change δ + z.1.val * (gap p z.2.val - δ) = gap p z.2.val
    rw [eq,sub_self,mul_zero,add_zero]
  obtain ⟨H,hA,hB⟩ := paste_closed_maps ha hb (fun z => le_total (gap p z.2.val) δ) f g agree
  refine ⟨H,?_,?_,?_,fun x hx => hA ⟨(0,x),hx⟩⟩
  · intro x
    rcases le_total (gap p x.val) δ with hx | hx
    · exact hA ⟨(1,x),hx⟩
    refine (hB ⟨(1,x),hx⟩).trans (fixedLevel ⟨(1,x),hx⟩ ?_)
    change δ + (1 : ℝ) * (gap p x.val - δ) = gap p x.val
    ring
  · intro z
    rcases le_total (gap p z.2.val) δ with hz | hz
    · have h : H z = z.2 := hA ⟨z,hz⟩
      rw [h]
    have h : H z = g ⟨z,hz⟩ := hB ⟨z,hz⟩
    rw [h,gg]
    exact hi _
  · intro x
    rcases le_total (gap p x.val) δ with hx | hx
    · have h : H (0,x) = x := hA ⟨(0,x),hx⟩
      rwa [h]
    have h : H (0,x) = g ⟨(0,x),hx⟩ := hB ⟨(0,x),hx⟩
    rw [h,gg]
    change δ + (0 : ℝ) * _ ≤ δ
    simp

theorem tube_equiv_open (hb : 0 < b) (e : annulus K p b⁻¹ ≃ₜ F × Ici b)
    (he : ∀ x, (e x).2.val = (gap p x.val)⁻¹) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(tube p K b) ↥(openTube p K b)) := by
  have h := inv_pos.mpr hb
  obtain ⟨H,h₁,hm,h₀,_⟩ := tube_motion p e he _ (half_pos h)
  let T := tube p K b
  let U := openTube p K b
  let i : C(↥U, ↥T) := ⟨fun x => ⟨x.val,x.property.1,(show gap p x.val < b⁻¹ from x.property.2).le⟩,
    continuous_subtypeVal.subtype_mk _⟩
  let c : C(↥T, ↥U) := ⟨fun x => ⟨(H (0,x)).val,(H (0,x)).property.1,
    (h₀ x).trans_lt (half_lt_self h)⟩,by fun_prop⟩
  refine ⟨⟨c,i,⟨⟨H,fun _ => rfl,h₁⟩⟩,?_⟩⟩
  let k := fun z : unitInterval × ↥U => H (z.1,i z.2)
  have hk (z : unitInterval × ↥U) : (k z).val ∈ U :=
    ⟨(k z).property.1,(hm (z.1,i z.2)).trans_lt z.2.property.2⟩
  refine ⟨⟨⟨fun z => ⟨(k z).val,hk z⟩,by unfold k; fun_prop⟩,fun _ => rfl,?_⟩⟩
  intro x
  exact Subtype.ext (congrArg (fun a : T => a.val) (h₁ (i x)))

end TorusLocalization
