import KingWalterUnitLink

/-! Transport the normalized puncture calculation to genuine fiber
coordinates of a vector bundle, retaining continuity in the base. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace KingWalterExperiment
open Topology Module KingDimcaExperiment KroneckerOrdinarySingularEuler
open scoped ContinuousMap

variable {B Z V W ι : Type} [TopologicalSpace B] [TopologicalSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {A : VectorBundleCore ℂ Z V ι} {Q : Z → W →ₗ[ℂ] W}
  {j : Z → V →ₗ[ℂ] W} {r : Z → W →ₗ[ℂ] V}

def bundleUnitLink (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : VectorBundleCore ℂ Z V ι) (q : B → Z) (σ : B → V) (a : B) : Prop :=
  let n := finrank ℝ E - 1
  let L := Dual ℚ (Homology (TopCat.of (nonzeroVectors E)) n)
  σ a = 0 ∧ finrank ℚ L = 1 ∧
  ∃ d : ℝ, ∃ hd : 0 < d, ∃ b : Metric.ball (0 : E) d → B,
    IsOpenEmbedding b ∧ b ⟨0,Metric.mem_ball_self hd⟩ = a ∧
    ∃ t : Metric.ball (0 : E) d → E ≃ₗ[ℂ] V,
      (∀ v, Continuous fun z => (⟨q (b z),t z v⟩ : A.TotalSpace)) ∧
      ∃ i m : C(linkDomain E d,nonzeroVectors E),
        (∀ z, (i z).val = z.val) ∧
        (∀ z : linkDomain E d, σ (b ⟨z.val,z.property.1⟩) = t ⟨z.val,z.property.1⟩ (m z).val) ∧
        homologyMapQ (TopCat.ofHom m) n = homologyMapQ (TopCat.ofHom i) n ∧
        ∀ μ : L, μ ≠ 0 → ∃ z, μ (homologyMapQ (TopCat.ofHom i) n z) = 1 ∧
          μ (homologyMapQ (TopCat.ofHom m) n z) = 1

theorem recovered_frame_bijective (h : realizesCore id A Q j r) (x : Z)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E →ₗ[ℂ] W)
    (hf : fixedFrame (Q x) f) : Function.Bijective ((r x).comp f) := by
  obtain ⟨_,_,_,hl,hr⟩ := h
  have hh (v : E) : j x (r x (f v)) = f v := (hr x _).trans ((hf.2 _).mpr ⟨v,rfl⟩)
  constructor
  · intro v w he
    exact hf.1 ((hh v).symm.trans ((congrArg (j x) he).trans (hh w)))
  · intro v
    have he : Q x (j x v) = j x v := (hr x _).symm.trans (congrArg (j x) (hl x v))
    obtain ⟨w,hw⟩ := (hf.2 _).mp he
    exact ⟨w,(congrArg (r x) hw).trans (hl x v)⟩

theorem recover_unit_link (h : realizesCore id A Q j r) (q : B → Z) (hq : Continuous q)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (σ : B → W) (a : B) (ha : unitLink E (fun p => Q (q p)) σ a) :
    bundleUnitLink E A q (fun p => r (q p) (σ p)) a := by
  obtain ⟨hz,hd,d,h₀,b,ho,hb,t,hc,ht,i,m,hi,hm,he,hu⟩ := ha
  let e := fun z => LinearEquiv.ofBijective ((r (q (b z))).comp (t z))
    (recovered_frame_bijective h (q (b z)) (t z) (ht z))
  refine ⟨(congrArg (r (q a)) hz).trans (map_zero _),hd,d,h₀,b,ho,hb,e,
    ?_,i,m,hi,?_,he,hu⟩
  · intro v
    exact h.2.2.1.comp ((hq.comp ho.continuous).prodMk (hc v))
  · intro z
    exact congrArg (r (q (b ⟨z.val,z.property.1⟩))) (hm z)

theorem recovered_zero (h : realizesCore id A Q j r) (z : Z) (w : W) (hw : Q z w = w) :
    r z w = 0 ↔ w = 0 := by
  constructor
  · intro he
    exact ((h.2.2.2.2 z w).trans hw).symm.trans ((congrArg (j z) he).trans (map_zero _))
  · rintro rfl
    exact map_zero _

end KingWalterExperiment
