import RealSemialgebraic
import StableQuotientTopology
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Topology.Algebra.Group.Units

/-!
Real coordinates for the actual product-GL gauge group. A point stores both
the change-of-basis matrices and their inverses. The equations AB = BA = 1
define a closed real locus, including zero-dimensional matrix rings.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set KroneckerRingQuiverFamilies

variable {V : Type} (d : V → ℕ)

abbrev RealGaugeEntry := RealVertexEntry d ⊕ RealVertexEntry d

def gaugeForward (z : RealGaugeEntry d → ℝ) : VertexMap d ℂ :=
  decodeVertexMap d (z ∘ Sum.inl)

def gaugeBackward (z : RealGaugeEntry d → ℝ) : VertexMap d ℂ :=
  decodeVertexMap d (z ∘ Sum.inr)

def realGaugeLocus : Set (RealGaugeEntry d → ℝ) :=
  {z | (∀ v, gaugeForward d z v * gaugeBackward d z v = 1) ∧
    (∀ v, gaugeBackward d z v * gaugeForward d z v = 1)}

def encodeGauge (g : Gauge d ℂ) : RealGaugeEntry d → ℝ :=
  Sum.elim (encodeVertexMap d fun v => (g v).val)
    (encodeVertexMap d fun v => (g v).inv)

@[simp] theorem gaugeForward_encodeGauge (g : Gauge d ℂ) :
    gaugeForward d (encodeGauge d g) = fun v => (g v).val := by
  simp [gaugeForward, encodeGauge]

@[simp] theorem gaugeBackward_encodeGauge (g : Gauge d ℂ) :
    gaugeBackward d (encodeGauge d g) = fun v => (g v).inv := by
  simp [gaugeBackward, encodeGauge]

theorem encodeGauge_mem (g : Gauge d ℂ) : encodeGauge d g ∈ realGaugeLocus d := by
  simp only [realGaugeLocus, mem_ofPred_eq, gaugeForward_encodeGauge, gaugeBackward_encodeGauge]
  exact ⟨fun v => (g v).val_inv, fun v => (g v).inv_val⟩

def decodeGauge (z : realGaugeLocus d) : Gauge d ℂ := fun v =>
  ⟨gaugeForward d z.val v, gaugeBackward d z.val v, z.property.1 v, z.property.2 v⟩

@[simp] theorem decodeGauge_encodeGauge (g : Gauge d ℂ) :
    decodeGauge d ⟨encodeGauge d g, encodeGauge_mem d g⟩ = g := by
  funext v
  apply Units.ext
  exact congrFun (gaugeForward_encodeGauge d g) v

@[simp] theorem encodeGauge_decodeGauge (z : realGaugeLocus d) :
    encodeGauge d (decodeGauge d z) = z.val := by
  funext i
  rcases i with i | i <;> rcases i with ⟨⟨v, i, j⟩, b⟩ <;> cases b <;>
    rfl

/-- The real algebraic locus represents the production gauge group exactly. -/
def realGaugeEquiv : realGaugeLocus d ≃ Gauge d ℂ where
  toFun := decodeGauge d
  invFun g := ⟨encodeGauge d g, encodeGauge_mem d g⟩
  left_inv z := Subtype.ext (encodeGauge_decodeGauge d z)
  right_inv := decodeGauge_encodeGauge d

instance realGaugeGroup : Group (realGaugeLocus d) := (realGaugeEquiv d).group

@[simp] theorem decodeGauge_one : decodeGauge d (1 : realGaugeLocus d) = 1 :=
  (realGaugeEquiv d).apply_symm_apply _

@[simp] theorem decodeGauge_mul (g h : realGaugeLocus d) :
    decodeGauge d (g * h) = decodeGauge d g * decodeGauge d h :=
  (realGaugeEquiv d).apply_symm_apply _

theorem continuous_gaugeForward : Continuous (gaugeForward d) := by
  have heq : gaugeForward d = fun z v i j =>
      (z (Sum.inl (⟨v, i, j⟩, false)) : ℂ) +
        (z (Sum.inl (⟨v, i, j⟩, true)) : ℂ) * Complex.I := by
    funext z v i j
    apply Complex.ext <;> simp [gaugeForward, decodeVertexMap, decodeComplex]
  rw [heq]
  fun_prop

theorem continuous_gaugeBackward : Continuous (gaugeBackward d) := by
  have heq : gaugeBackward d = fun z v i j =>
      (z (Sum.inr (⟨v, i, j⟩, false)) : ℂ) +
        (z (Sum.inr (⟨v, i, j⟩, true)) : ℂ) * Complex.I := by
    funext z v i j
    apply Complex.ext <;> simp [gaugeBackward, decodeVertexMap, decodeComplex]
  rw [heq]
  fun_prop

theorem isClosed_realGaugeLocus : IsClosed (realGaugeLocus d) := by
  have heq : realGaugeLocus d =
      (⋂ v, {z | gaugeForward d z v * gaugeBackward d z v = 1}) ∩
      (⋂ v, {z | gaugeBackward d z v * gaugeForward d z v = 1}) := by
    ext z
    simp [realGaugeLocus]
  rw [heq]
  exact (isClosed_iInter fun v => isClosed_eq
    (((continuous_apply v).comp (continuous_gaugeForward d)).matrix_mul
      ((continuous_apply v).comp (continuous_gaugeBackward d))) continuous_const).inter
    (isClosed_iInter fun v => isClosed_eq
      (((continuous_apply v).comp (continuous_gaugeBackward d)).matrix_mul
        ((continuous_apply v).comp (continuous_gaugeForward d))) continuous_const)

theorem continuous_encodeGauge : Continuous (encodeGauge d) := by
  apply continuous_pi
  intro i
  rcases i with i | i
  · rcases i with ⟨⟨v, i, j⟩, b⟩
    have hv : Continuous (fun g : Gauge d ℂ => (g v).val) :=
      (Units.continuous_val : Continuous
        (fun u : (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ => u.val)).comp (continuous_apply v)
    have h : Continuous (fun g : Gauge d ℂ => (g v).val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hv)
    cases b
    · exact Complex.continuous_re.comp h
    · exact Complex.continuous_im.comp h
  · rcases i with ⟨⟨v, i, j⟩, b⟩
    have hv : Continuous (fun g : Gauge d ℂ => (g v).inv) :=
      (Units.continuous_coe_inv : Continuous
        (fun u : (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ => u.inv)).comp (continuous_apply v)
    have h : Continuous (fun g : Gauge d ℂ => (g v).inv i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hv)
    cases b
    · exact Complex.continuous_re.comp h
    · exact Complex.continuous_im.comp h

theorem continuous_decodeGauge : Continuous (decodeGauge d) := by
  apply continuous_pi
  intro v
  apply Units.continuous_iff.mpr
  exact ⟨((continuous_apply v).comp (continuous_gaugeForward d)).comp continuous_subtypeVal,
    ((continuous_apply v).comp (continuous_gaugeBackward d)).comp continuous_subtypeVal⟩

/-- The real coordinate model also has the production product-GL topology. -/
def realGaugeHomeomorph : realGaugeLocus d ≃ₜ Gauge d ℂ where
  __ := realGaugeEquiv d
  continuous_toFun := continuous_decodeGauge d
  continuous_invFun := (continuous_encodeGauge d).subtype_mk _

set_option maxHeartbeats 1000000 in
theorem continuous_realGauge_mul :
    Continuous (fun p : realGaugeLocus d × realGaugeLocus d => p.1 * p.2) := by
  change Continuous (fun p : realGaugeLocus d × realGaugeLocus d => (realGaugeHomeomorph d).symm
    ((realGaugeHomeomorph d) p.1 * (realGaugeHomeomorph d) p.2))
  exact (realGaugeHomeomorph d).symm.continuous.comp
    (((realGaugeHomeomorph d).continuous.comp continuous_fst).mul
      ((realGaugeHomeomorph d).continuous.comp continuous_snd))

theorem continuous_realGauge_inv : Continuous (Inv.inv : realGaugeLocus d → realGaugeLocus d) := by
  change Continuous (fun z : realGaugeLocus d =>
    (realGaugeHomeomorph d).symm ((realGaugeHomeomorph d z)⁻¹))
  exact (realGaugeHomeomorph d).symm.continuous.comp (realGaugeHomeomorph d).continuous.inv

instance realGauge_topologicalGroup : IsTopologicalGroup (realGaugeLocus d) where
  continuous_mul := continuous_realGauge_mul d
  continuous_inv := continuous_realGauge_inv d

end KingDimcaExperiment

#print axioms KingDimcaExperiment.realGaugeEquiv
#print axioms KingDimcaExperiment.isClosed_realGaugeLocus
#print axioms KingDimcaExperiment.realGaugeHomeomorph
#print axioms KingDimcaExperiment.continuous_realGauge_mul
#print axioms KingDimcaExperiment.continuous_realGauge_inv
