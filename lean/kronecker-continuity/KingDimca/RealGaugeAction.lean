import RealGaugeSemialgebraic
import DefinableOrbitModelTopology

/-!
The actual gauge action is a continuous semialgebraic group action in finite
real coordinates. Its orbits are the production stable orbits. Its relation
is closed on the stable locus. These are the action hypotheses needed by the
quotient-existence route; no quotient-existence conclusion is assumed.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open Set KroneckerRingQuiverFamilies KroneckerStableOrbitEuler RealPolynomialComplex

variable {V A : Type} (s t : A → V) (d : V → ℕ)

abbrev RealGaugeActionEntry := RealGaugeEntry d ⊕ RealRepresentationEntry s t d

def rawGaugeAction (z : RealGaugeActionEntry s t d → ℝ) : RealRepresentationEntry s t d → ℝ :=
  encodeRepresentation s t d fun a =>
    gaugeForward d (z ∘ Sum.inl) (t a) * decodeRepresentation s t d (z ∘ Sum.inr) a *
      gaugeBackward d (z ∘ Sum.inl) (s a)

def gaugeActionPolynomial (a : A) (i : Fin (d (t a))) (j : Fin (d (s a))) :
    RealPolynomialComplex (RealGaugeActionEntry s t d) :=
  sum fun l : Fin (d (s a)) => mul
    (sum fun k : Fin (d (t a)) => mul
      (vertexCoordinatePolynomial d (Sum.inl ∘ Sum.inl) (t a) i k)
      (coord (Sum.inr (⟨a, k, l⟩, false)) (Sum.inr (⟨a, k, l⟩, true))))
    (vertexCoordinatePolynomial d (Sum.inl ∘ Sum.inr) (s a) l j)

@[simp] theorem eval_gaugeActionPolynomial (a : A) (i : Fin (d (t a))) (j : Fin (d (s a)))
    (z : RealGaugeActionEntry s t d → ℝ) :
    (gaugeActionPolynomial s t d a i j).eval z =
      (gaugeForward d (z ∘ Sum.inl) (t a) * decodeRepresentation s t d (z ∘ Sum.inr) a *
        gaugeBackward d (z ∘ Sum.inl) (s a)) i j := by
  simp [gaugeActionPolynomial, Matrix.mul_apply, gaugeForward, gaugeBackward,
    decodeVertexMap, decodeRepresentation, decodeComplex, Function.comp_def]

theorem rawGaugeAction_eq_gauge (g : realGaugeLocus d) (x : RealRepresentationEntry s t d → ℝ) :
    rawGaugeAction s t d (Sum.elim g.val x) =
      encodeRepresentation s t d (gauge s t d (decodeGauge d g) (decodeRepresentation s t d x)) :=
  rfl

theorem continuous_rawGaugeAction : Continuous (rawGaugeAction s t d) := by
  have hG : Continuous (fun z : RealGaugeActionEntry s t d → ℝ => z ∘ Sum.inl) :=
    continuous_pi fun i => continuous_apply (Sum.inl i)
  have hM : Continuous (fun z : RealGaugeActionEntry s t d → ℝ => z ∘ Sum.inr) :=
    continuous_pi fun i => continuous_apply (Sum.inr i)
  apply (continuous_encodeRepresentation s t d).comp
  apply continuous_pi
  intro a
  exact ((((continuous_apply (t a)).comp (continuous_gaugeForward d)).comp hG).matrix_mul
    (((continuous_apply a).comp (continuous_decodeRepresentation s t d)).comp hM)).matrix_mul
      (((continuous_apply (s a)).comp (continuous_gaugeBackward d)).comp hG)

variable [Fintype V] [Fintype A]

omit [Fintype V] in
theorem rawGaugeAction_isSemialgebraicMap : TauCeti.IsSemialgebraicMap (rawGaugeAction s t d) := by
  unfold rawGaugeAction
  simpa only [eval_gaugeActionPolynomial, encodeRepresentation] using
    isSemialgebraicMap_encodeComplex_eval
      (fun i : RepresentationEntry s t d => gaugeActionPolynomial s t d i.1 i.2.1 i.2.2)

def realGaugeActionDomain (θ : V → ℤ) : Set (RealGaugeActionEntry s t d → ℝ) :=
  {z | z ∘ Sum.inl ∈ realGaugeLocus d ∧ z ∘ Sum.inr ∈ realStableLocus s t d θ}

theorem realGaugeActionDomain_isSemialgebraic (θ : V → ℤ) :
    TauCeti.IsSemialgebraic (realGaugeActionDomain s t d θ) :=
  ((realGaugeLocus_isSemialgebraic d).preimage_comp Sum.inl).inter
    ((realStableLocus_isSemialgebraic s t d θ).preimage_comp Sum.inr)

/-- Restriction of the polynomial action to the actual gauge group and stable locus. -/
theorem stableGaugeAction_isSemialgebraicOn (θ : V → ℤ) :
    TauCeti.IsSemialgebraicOn (rawGaugeAction s t d) (realGaugeActionDomain s t d θ) :=
  (rawGaugeAction_isSemialgebraicMap s t d).isSemialgebraicOn
    (realGaugeActionDomain_isSemialgebraic s t d θ)

def realGaugeAct (θ : V → ℤ) (g : realGaugeLocus d)
    (x : realStableLocus s t d θ) : realStableLocus s t d θ :=
  (stableRealHomeomorph s t d θ).symm
    ((KroneckerGaugeStableHomeomorphism.homeomorph s t d θ (decodeGauge d g))
      ((stableRealHomeomorph s t d θ) x))

@[simp] theorem stableRealHomeomorph_realGaugeAct (θ : V → ℤ)
    (g : realGaugeLocus d) (x : realStableLocus s t d θ) :
    stableRealHomeomorph s t d θ (realGaugeAct s t d θ g x) =
      (KroneckerGaugeStableHomeomorphism.homeomorph s t d θ (decodeGauge d g))
        ((stableRealHomeomorph s t d θ) x) :=
  (stableRealHomeomorph s t d θ).apply_symm_apply _

theorem realGaugeAct_val (θ : V → ℤ) (g : realGaugeLocus d) (x : realStableLocus s t d θ) :
    (realGaugeAct s t d θ g x).val = rawGaugeAction s t d (Sum.elim g.val x.val) := rfl

theorem realGaugeAct_one (θ : V → ℤ) (x : realStableLocus s t d θ) :
    realGaugeAct s t d θ 1 x = x := by
  apply (stableRealHomeomorph s t d θ).injective
  rw [stableRealHomeomorph_realGaugeAct]
  apply Subtype.ext
  change gauge s t d (decodeGauge d 1) _ = _
  rw [decodeGauge_one, gauge_one]

theorem realGaugeAct_mul (θ : V → ℤ) (g h : realGaugeLocus d) (x : realStableLocus s t d θ) :
    realGaugeAct s t d θ (g * h) x = realGaugeAct s t d θ g (realGaugeAct s t d θ h x) := by
  apply (stableRealHomeomorph s t d θ).injective
  simp only [stableRealHomeomorph_realGaugeAct]
  apply Subtype.ext
  change gauge s t d (decodeGauge d (g * h)) _ = gauge s t d (decodeGauge d g) _
  rw [decodeGauge_mul, gauge_mul]
  rfl

theorem continuous_realGaugeAct (θ : V → ℤ) :
    Continuous (fun p : realGaugeLocus d × realStableLocus s t d θ =>
      realGaugeAct s t d θ p.1 p.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : realGaugeLocus d × realStableLocus s t d θ =>
    (realGaugeAct s t d θ p.1 p.2).val)
  simp only [realGaugeAct_val]
  apply (continuous_rawGaugeAction s t d).comp
  apply continuous_pi
  intro i
  cases i with
  | inl i => exact (continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)
  | inr i => exact (continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)

theorem realGaugeAct_orbit_iff (θ : V → ℤ) (x y : realStableLocus s t d θ) :
    (∃ g : realGaugeLocus d, realGaugeAct s t d θ g x = y) ↔
      orbitRel s t d θ ((stableRealHomeomorph s t d θ) x)
        ((stableRealHomeomorph s t d θ) y) := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨decodeGauge d g, ?_⟩
    have h := congrArg (stableRealHomeomorph s t d θ) hg
    rw [stableRealHomeomorph_realGaugeAct] at h
    exact congrArg Subtype.val h
  · rintro ⟨g, hg⟩
    refine ⟨(realGaugeEquiv d).symm g, ?_⟩
    apply (stableRealHomeomorph s t d θ).injective
    rw [stableRealHomeomorph_realGaugeAct]
    apply Subtype.ext
    change gauge s t d (decodeGauge d ((realGaugeEquiv d).symm g)) _ = _
    rw [show decodeGauge d ((realGaugeEquiv d).symm g) = g from
      (realGaugeEquiv d).apply_symm_apply g]
    exact hg

theorem isClosed_realGaugeAct_orbit (θ : V → ℤ) :
    IsClosed {p : realStableLocus s t d θ × realStableLocus s t d θ |
      ∃ g : realGaugeLocus d, realGaugeAct s t d θ g p.1 = p.2} := by
  have h := (isClosed_orbitRel s t d θ).preimage
    (((stableRealHomeomorph s t d θ).continuous.comp continuous_fst).prodMk
      ((stableRealHomeomorph s t d θ).continuous.comp continuous_snd))
  convert h using 1
  ext p
  exact realGaugeAct_orbit_iff s t d θ p.1 p.2

end KingDimcaExperiment

#print axioms KingDimcaExperiment.rawGaugeAction_isSemialgebraicMap
#print axioms KingDimcaExperiment.stableGaugeAction_isSemialgebraicOn
#print axioms KingDimcaExperiment.realGaugeAct_val
#print axioms KingDimcaExperiment.realGaugeAct_one
#print axioms KingDimcaExperiment.realGaugeAct_mul
#print axioms KingDimcaExperiment.continuous_realGaugeAct
#print axioms KingDimcaExperiment.realGaugeAct_orbit_iff
#print axioms KingDimcaExperiment.isClosed_realGaugeAct_orbit
