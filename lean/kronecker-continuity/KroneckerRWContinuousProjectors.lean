import KroneckerRWCompactProjectors

/-! On fixed stable matrices the normalized projectors vary continuously.
We use a compact fibre only for the tuple of auxiliary operators. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization.CompactProjection
open KroneckerFiniteQuiverHom KroneckerPublishedModuli Module Topology
attribute [local instance] Classical.decEq Classical.propDecidable
variable (D : Datum) (I : Finset ℤ) (w : D.A → ℤ)
    {X : Type} [TopologicalSpace X] (m : X → Mat D)

def incidence := {z : X × UnitTuple D I | Good D I w (m z.1) z.2}

private theorem closed_all {Y J : Type} [TopologicalSpace Y] {r : Y → J → Prop}
    (h : ∀ i, IsClosed {y | r y i}) : IsClosed {y | ∀ i, r y i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem closed_incidence (hm : Continuous m) : IsClosed (incidence D I w m) := by
  have hM := hm.comp (continuous_fst (Y := UnitTuple D I))
  have hP (v : D.V) (n : ℤ) : Continuous (fun z : X × UnitTuple D I => read D I z.2 v n) :=
    (continuous_read D I v n).comp continuous_snd
  have hb : Continuous (fun z : X × UnitTuple D I => z.2.val.1) :=
    continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)
  have iffEq {R : Representation D.source D.target D.dimension} {b : ℂ}
      {P : ∀ v, ℤ → End ℂ (Space (D.dimension v))} :
      ProjectorEquations R w b P ↔
        (∀ e n x, P (D.target e) (n+w e) (R.arrow e x) = R.arrow e (P (D.source e) n x)) ∧
        (∀ v i j x, P v i (P v j x) = if j = i then b • P v j x else 0) ∧
        (∀ v n, n < 0 → ∀ x, P v n x = 0) :=
    ⟨fun h => ⟨h.commute,h.product,h.negative⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  unfold incidence Good
  simp only [iffEq,Set.ofPred_and]
  refine IsClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)) ?_
  · refine closed_all fun e => closed_all fun n =>
      closed_all fun x => isClosed_eq ?_ ?_
    · exact (hP _ _).clm_apply (continuous_arrow D hM e continuous_const)
    · exact continuous_arrow D hM e ((hP _ _).clm_apply continuous_const)
  · refine closed_all fun v => closed_all fun i =>
      closed_all fun j => closed_all fun x => isClosed_eq
        ((hP v i).clm_apply ((hP v j).clm_apply continuous_const)) ?_
    by_cases he : j = i
    · simp only [ite_eq_left he]
      exact hb.smul ((hP v j).clm_apply continuous_const)
    · simp only [ite_eq_right he]
      exact continuous_const
  · refine closed_all fun v => closed_all fun n => ?_
    by_cases h : n < 0
    · simp only [h, true_implies]
      exact closed_all fun x => isClosed_eq ((hP v n).clm_apply (continuous_const (y := x)))
        continuous_const
    · simp [h]
  · rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun v => isClosed_le hb.norm (hP v 0).norm

theorem continuous_piece (hm : Continuous m) (hs : ∀ x, Stable D.weight (linear D (m x)))
    (G : ∀ x, Grading (linear D (m x)) w) (hn : ∀ x, Normal (G x).vector)
    (hi : ∀ x, ∀ p ∈ (G x).vector.support, p.2 ∈ I) (v : D.V) (n : ℤ) :
    Continuous (fun x => LinearMap.toContinuousLinearMap ((G x).piece v n)) := by
  let : ProperSpace (Parameter D I) := FiniteDimensional.proper ℂ _
  let : CompactSpace (UnitTuple D I) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let Z := incidence D I w m
  let q : Z → X := fun z => z.val.1
  have hc : IsClosed Z := closed_incidence D I w m hm
  have hq : IsQuotientMap q := by
    apply IsClosedMap.isQuotientMap (f := q)
    · exact isClosedMap_fst_of_compactSpace.comp hc.isClosedEmbedding_subtypeVal.isClosedMap
    · exact continuous_fst.comp continuous_subtypeVal
    · intro x
      obtain ⟨p,hp⟩ := has_good D I w (G x) (hn x) (hi x)
      exact ⟨⟨(x,p),hp⟩,rfl⟩
  apply hq.continuous_iff.mpr
  let p : Z → UnitTuple D I := fun z => z.val.2
  have hp : Continuous p := continuous_snd.comp continuous_subtypeVal
  have hz (z : Z) := good_spec D I w (G (q z)) (hs (q z)) (hn (q z)) (p z) z.property
  have hb : Continuous (fun z => (p z).val.1) :=
    continuous_fst.comp (continuous_subtypeVal.comp hp)
  have hh := (hb.inv₀ (fun z => (hz z).1)).smul ((continuous_read D I v n).comp hp)
  apply hh.congr
  intro z
  apply ContinuousLinearMap.ext
  intro x
  change (p z).val.1⁻¹ • entries D I (p z) v n x = (G (q z)).piece v n x
  rw [(hz z).2 v n, LinearMap.smul_apply, inv_smul_smul₀ (hz z).1]

end TorusLocalization.CompactProjection
