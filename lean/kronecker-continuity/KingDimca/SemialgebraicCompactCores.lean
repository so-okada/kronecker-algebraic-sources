import RealSemialgebraic
import RealGaugeAction
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology

/-! Compact semialgebraic cores inside open real semialgebraic sets.
The two parameters are a norm bound and a positive distance from the complement.
Every point of an open set lies in some such core. -/
noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set Metric MvPolynomial
variable {σ : Type} [Fintype σ]

def compactCore (S : Set (σ → ℝ)) (r ε : ℝ) : Set (σ → ℝ) :=
  {x | ‖x‖ ≤ r ∧ ∀ y ∉ S, ε ≤ dist x y}

theorem compactCore_subset (S : Set (σ → ℝ)) (r ε : ℝ) (hε : 0 < ε) :
    compactCore S r ε ⊆ S := by
  intro x hx
  by_contra h
  have := hx.2 x h
  simp only [dist_self] at this
  exact (not_le_of_gt hε) this

theorem compactCore_isCompact (S : Set (σ → ℝ)) (r ε : ℝ) :
    IsCompact (compactCore S r ε) := by
  have hclosed : IsClosed {x : σ → ℝ | ∀ y ∉ S, ε ≤ dist x y} := by
    have h := isClosed_iInter fun y : σ → ℝ =>
      isClosed_iInter fun _ : y ∉ S =>
        isClosed_le (show Continuous (fun _ : σ → ℝ => ε) from continuous_const)
          (show Continuous (fun x : σ → ℝ => dist x y) from continuous_id.dist continuous_const)
    simpa only [ofPred_forall] using h
  have h := (isCompact_closedBall (0 : σ → ℝ) r).inter_right hclosed
  convert h using 1
  ext x
  simp [compactCore, Metric.mem_closedBall]

theorem compactCore_isSemialgebraic {S : Set (σ → ℝ)} (hS : TauCeti.IsSemialgebraic S)
    (r ε : ℝ) : TauCeti.IsSemialgebraic (compactCore S r ε) := by
  have hd := TauCeti.isSemialgebraic_setOf_dist_eval_lt
    (fun i : σ => (X (Sum.inl i) : MvPolynomial (σ ⊕ σ) ℝ))
    (fun i : σ => X (Sum.inr i)) (C ε)
  have h := ((hS.preimage_comp Sum.inr).union hd.compl).setOf_forall_sumElim
  have hball := TauCeti.isSemialgebraic_closedBall (0 : σ → ℝ) r
  convert hball.inter h using 1
  ext x
  simp [compactCore, Metric.mem_closedBall, or_iff_not_imp_left]

theorem exists_compactCore_of_isOpen {S : Set (σ → ℝ)} (hS : IsOpen S)
    {x : σ → ℝ} (hx : x ∈ S) :
    ∃ r ε : ℝ, 0 < ε ∧ x ∈ compactCore S r ε := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS x hx
  refine ⟨‖x‖, ε, hε, le_rfl, ?_⟩
  intro y hy
  apply le_of_not_gt
  intro hdist
  exact hy (hball (by simpa [Metric.mem_ball, dist_comm] using hdist))

/-- Compactness uses closedness on the source subtype, not ambient closedness. -/
theorem compact_fiber_of_closed_relation {X : Type} [TopologicalSpace X]
    {S C : Set X} (hC : IsCompact C) (hCS : C ⊆ S)
    (R : S → S → Prop) (hR : IsClosed {p : S × S | R p.1 p.2}) (x : S) :
    IsCompact {y : X | ∃ hy : y ∈ C, R x ⟨y, hCS hy⟩} := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let f : C → S := fun y => ⟨y.val, hCS y.property⟩
  have hf : Continuous f := continuous_subtypeVal.subtype_mk _
  have hc : IsClosed {y : C | R x (f y)} :=
    hR.preimage (continuous_const.prodMk hf)
  have hi := hc.isCompact.image continuous_subtypeVal
  convert hi using 1
  ext y
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨⟨y, hy⟩, h, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.property, hz⟩

theorem stableOrbit_compactCore_fiber {V A : Type} [Fintype V] [Fintype A]
    (s t : A → V) (d : V → ℕ) (θ : V → ℤ)
    (x : realStableLocus s t d θ) (r ε : ℝ) (hε : 0 < ε) :
    IsCompact {y : RealRepresentationEntry s t d → ℝ |
      ∃ hy : y ∈ compactCore (realStableLocus s t d θ) r ε,
        ∃ g : realGaugeLocus d, realGaugeAct s t d θ g x =
          ⟨y, compactCore_subset _ r ε hε hy⟩} :=
  compact_fiber_of_closed_relation (compactCore_isCompact _ r ε)
    (compactCore_subset _ r ε hε)
    (fun x y => ∃ g : realGaugeLocus d, realGaugeAct s t d θ g x = y)
    (isClosed_realGaugeAct_orbit s t d θ) x
end KingDimcaExperiment
#print axioms KingDimcaExperiment.compactCore_subset
#print axioms KingDimcaExperiment.compactCore_isCompact
#print axioms KingDimcaExperiment.compactCore_isSemialgebraic
#print axioms KingDimcaExperiment.exists_compactCore_of_isOpen

#print axioms KingDimcaExperiment.compact_fiber_of_closed_relation
#print axioms KingDimcaExperiment.stableOrbit_compactCore_fiber
