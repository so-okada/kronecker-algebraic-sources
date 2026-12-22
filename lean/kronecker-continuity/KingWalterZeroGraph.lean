import KingWalterUnitLink

/-! The global zero locus is exactly a continuous graph over the diagonal.
In particular the section avoids zero on the full inverse image of the
deleted diagonal, independently of any choice of charts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerAllMPublishedDatum KroneckerApplicationScope KroneckerOrdinarySingularEuler
open CategoryTheory
open scoped Topology

theorem compact_zero_graph {X L W : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace L] [CompactSpace L] [TopologicalSpace W] [T1Space W] [Zero W]
    (f : X × L → W) (hf : Continuous f) (u : X → L)
    (hu : ∀ x l, f (x,l) = 0 ↔ l = u x) : Continuous u := by
  rw [continuous_iff_isClosed]
  intro V hv
  let C := (f ⁻¹' {0}) ∩ (Prod.snd ⁻¹' V)
  have hc : IsClosed C := (isClosed_singleton.preimage hf).inter (hv.preimage continuous_snd)
  have he : u ⁻¹' V = Prod.fst '' C := by
    apply Set.ext
    intro x
    constructor
    · intro h
      exact ⟨(x,u x),⟨(hu x _).mpr rfl,h⟩,rfl⟩
    · rintro ⟨⟨y,l⟩,⟨hz,hl⟩,rfl⟩
      have h := (hu y l).mp hz
      change u y ∈ V
      rw [← h]
      exact hl
  rw [he]
  exact continuous_fst.isClosedMap C hc

variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)
  {α : D.V → ℤ} (hα : degree D α = 1)
  {Z H K : Type} [TopologicalSpace Z]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
  {q : Y × Y → Z} {R : Z → H →ₗ[ℂ] H} {S : Z → K →ₗ[ℂ] K}
  {j : Y × Y → VertexSpace D →ₗ[ℂ] H} {r : Y × Y → H →ₗ[ℂ] VertexSpace D}
  {k : Y × Y → ArrowCoords D →ₗ[ℂ] K} {s : Y × Y → K →ₗ[ℂ] ArrowCoords D}

variable [FiniteDimensional ℂ H]

theorem incidence_zero_diagonal
    (ha : realizesCore q (vertexHomBundle D hz P hα) R j r)
    (hb : realizesCore q (arrowHomBundle D hz P hα) S k s)
    (x y : Y) (L : Projectivization ℂ H)
    (h : incidenceSection D hz P j r k ((x,y),L) = 0) : x = y := by
  let d := incidenceMatrix D hz P
  have he := (lineRestriction_zero_iff (ambientOperator j r k d (x,y)) L).mp h
  have hz' := (ambientOperator_zero_iff ha hb d (x,y) L.rep).mp he
  exact ((incidence_zero_iff D hz P x y (splitCoordinates (j (x,y)) (r (x,y))
    (ha.2.2.2.1 (x,y))) L.rep L.rep_ne_zero).mp hz').1

theorem incidence_zero_graph [CompactSpace Y] [T2Space Y]
    (ha : realizesCore q (vertexHomBundle D hz P hα) R j r)
    (hb : realizesCore q (arrowHomBundle D hz P hα) S k s) :
    ∃ u : C(Y,Projectivization ℂ H), ∀ x y L,
      incidenceSection D hz P j r k ((x,y),L) = 0 ↔ y = x ∧ L = u x := by
  let : CompactSpace (Projectivization ℂ H) := projective_compact H
  let σ := incidenceSection D hz P j r k
  obtain ⟨_,hc,_,hs⟩ := incidenceSection_spec D hz P hα ha hb
  have ex (x : Y) : ∃ p : Y × Projectivization ℂ H, σ ((x,p.1),p.2) = 0 ∧
      ∀ v : Y × Projectivization ℂ H, σ ((x,v.1),v.2) = 0 → v = p := hs x
  choose p hp hu using ex
  have he (x : Y) : (p x).1 = x :=
    (incidence_zero_diagonal D hz P hα ha hb x _ _ (hp x)).symm
  let u := fun x => (p x).2
  have h (x y : Y) (L : Projectivization ℂ H) : σ ((x,y),L) = 0 ↔ y = x ∧ L = u x := by
    constructor
    · intro hz'
      have hh := hu x (y,L) hz'
      exact ⟨(congrArg Prod.fst hh).trans (he x),congrArg Prod.snd hh⟩
    · rintro ⟨hy,heq⟩
      subst y L
      have h0 := hp x
      rw [he x] at h0
      exact h0
  have hcont : Continuous u := by
    apply compact_zero_graph (fun z : Y × Projectivization ℂ H => σ ((z.1,z.1),z.2))
      (hc.comp ((continuous_fst.prodMk continuous_fst).prodMk continuous_snd))
    intro x L
    exact (h x x L).trans (and_iff_right rfl)
  exact ⟨⟨u,hcont⟩,h⟩

end KingWalterExperiment
