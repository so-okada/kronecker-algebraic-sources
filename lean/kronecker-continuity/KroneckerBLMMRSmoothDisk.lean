import KroneckerBLMMRSmoothDistance

/-! # Coordinate balls with convex pullbacks -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace BLMMRPrimitive.Flags
open Filter Set Topology
open scoped ContDiff

variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X]
    {D : Set E} {q : D → X} {i j : X}

namespace OrbitChart

variable (P : OrbitChart q i) (Q : OrbitChart q j)

def cost (z : Q.domain) (v : Model Q.r Q.n) : ℝ :=
  ‖euclid _ (v - z.val)‖ ^ 2

def disk (z : Q.domain) (r : ℝ) : Set X := Q.chart '' {u | Q.cost z u.val < r}

theorem disk_small (H : OrbitEquations V q) (z : Q.domain)
    (O : Set X) (ho : IsOpen O) (hx : Q.chart z ∈ O) :
    ∃ r : ℝ, IsOpen (Q.disk z r) ∧ Q.chart z ∈ Q.disk z r ∧ Q.disk z r ⊆ O := by
  let e := euclid (Model Q.r Q.n)
  let W := (Subtype.val : Q.domain → _) '' (Q.chart ⁻¹' O)
  have hw : IsOpen W := Q.opened.isOpenMap_subtypeVal _ (ho.preimage (Q.embedding H).continuous)
  have hz : z.val ∈ W := ⟨z,hx,rfl⟩
  have h : Continuous (fun u => e.symm u + z.val) := e.symm.continuous.add continuous_const
  have h0 : e.symm 0 + z.val ∈ W := by simpa using hz
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp ((hw.preimage h).mem_nhds h0)
  have hc : Continuous (fun v : Q.domain => Q.cost z v.val) :=
    (e.continuous.comp (continuous_subtypeVal.sub continuous_const)).norm.pow 2
  refine ⟨ε^2,(Q.embedding H).isOpenMap _ (isOpen_lt hc continuous_const),⟨z,?_,rfl⟩,?_⟩
  · change ‖e (z.val-z.val)‖ ^ 2 < ε ^ 2
    rw [sub_self,map_zero,norm_zero]
    exact pow_lt_pow_left₀ hε le_rfl (by decide)
  · rintro _ ⟨v,hv,rfl⟩
    have hl : ‖e (v.val-z.val)‖ < ε :=
      lt_of_not_ge fun hn => (not_lt_of_ge (pow_le_pow_left₀ hε.le hn 2)) hv
    have hW : e.symm (e (v.val-z.val)) + z.val ∈ W :=
      hb (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hl))
    rw [ContinuousLinearEquiv.symm_apply_apply,sub_add_cancel] at hW
    obtain ⟨u,hu,he⟩ := hW
    exact (show u = v from Subtype.ext he) ▸ hu

theorem convex_transition (H : OrbitEquations V q)
    (y : P.domain) (z : Q.domain) (h : P.chart y = Q.chart z) :
    ∃ (B : Set (Model P.r P.n)) (f : Model P.r P.n → Model Q.r Q.n),
      IsOpen B ∧ y.val ∈ B ∧ B ⊆ P.domain ∧ ConvexOn ℝ B (Q.cost z ∘ f) ∧
      ∀ v : P.domain, v.val ∈ B → ∃ hw : f v.val ∈ Q.domain,
        P.chart v = Q.chart ⟨f v.val,hw⟩ := by
  obtain ⟨f,hf,hf0,hu⟩ := P.transition H Q y z h
  obtain ⟨g,hg,hg0,hv⟩ := Q.transition H P z y h.symm
  have ht : Tendsto f (𝓝 y.val) (𝓝 z.val) := by rw [← hf0]; exact hf.continuousAt
  have hinv : ∀ᶠ v in 𝓝 y.val, g (f v) = v := by
    filter_upwards [hu,ht.eventually hv] with v h₁ h₂
    obtain ⟨ha,hb,he⟩ := h₁
    obtain ⟨hc,hd,he'⟩ := h₂
    exact congrArg Subtype.val ((P.embedding H).injective (he.trans he').symm)
  have hf' : ContDiffAt ℝ 2 f y.val := (hf.restrict_scalars ℝ).of_le le_top
  have hg' : ContDiffAt ℝ 2 g (f y.val) := by
    rw [hf0]
    exact (hg.restrict_scalars ℝ).of_le le_top
  let U := {v : Model P.r P.n | ∃ ha : v ∈ P.domain, ∃ hb : f v ∈ Q.domain,
    P.chart ⟨v,ha⟩ = Q.chart ⟨f v,hb⟩}
  have hu' : U ∈ 𝓝 y.val := hu
  obtain ⟨B,ho,hy,hb,hc⟩ := distance_convex hu' hf' hg' hinv
  rw [hf0] at hc
  exact ⟨B,f,ho,hy,fun _ hv' => (hb hv').choose,hc,fun _ hv' => (hb hv').choose_spec⟩

theorem convex_disk (H : OrbitEquations V q) (z : Q.domain) (hx : Q.chart z ∈ range P.chart) :
    ∃ W : Set X, IsOpen W ∧ Q.chart z ∈ W ∧ ∀ r, Q.disk z r ⊆ W →
      Q.disk z r ⊆ range P.chart ∧
      Convex ℝ ((Subtype.val : P.domain → _) '' (P.chart ⁻¹' Q.disk z r)) := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨B,f,ho,hm,hb,hc,he⟩ := P.convex_transition Q H y z hy
  let W := P.chart '' {v : P.domain | v.val ∈ B}
  refine ⟨W,(P.embedding H).isOpenMap _ (ho.preimage continuous_subtypeVal),
    ⟨y,hm,hy⟩,?_⟩
  intro r hr
  refine ⟨fun _ h => Set.image_subset_range _ _ (hr h), ?_⟩
  have eq : (Subtype.val : P.domain → _) '' (P.chart ⁻¹' Q.disk z r) =
      {v | v ∈ B ∧ (Q.cost z ∘ f) v < r} := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨u',hu',huu⟩ := hr hu
      have huv : u.val ∈ B := (P.embedding H).injective huu ▸ hu'
      obtain ⟨hQ,hq⟩ := he u huv
      obtain ⟨p,hp,hpu⟩ := hu
      have hp' : p = ⟨f u.val,hQ⟩ := (Q.embedding H).injective (hpu.trans hq)
      rw [hp'] at hp
      exact ⟨huv,hp⟩
    · rintro ⟨hv,hl⟩
      let u : P.domain := ⟨v,hb hv⟩
      obtain ⟨hw,hq⟩ := he u hv
      exact ⟨u,⟨⟨f v,hw⟩,hl,hq.symm⟩,rfl⟩
  rw [eq]
  exact hc.convex_lt r

end OrbitChart
end BLMMRPrimitive.Flags
end
