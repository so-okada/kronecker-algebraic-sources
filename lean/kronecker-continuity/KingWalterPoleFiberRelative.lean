import KingWalterSuspensionSides
import KingWalterRelativePoint
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Section

/-! Excision identifies local homology at zero in a real vector space
with the relative homology of its punctured suspension supported on the
positive zero ray. The north section itself induces the isomorphism.
This is a fiberwise comparison, prior to any incidence-chart argument. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology Module
open DifferentialGeometry.Homology KroneckerOrdinarySingularEuler KingDimcaExperiment
open scoped unitInterval Topology

theorem local_excision_subtype {X : Type} [TopologicalSpace X]
    (U K : Set X) (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) (r : ℕ) :
    IsIso (TauCeti.localHomologyMap rationalCoefficients (ContinuousMap.subtypeVal U)
      (S := Subtype.val ⁻¹' K) (T := K) (Set.Subset.rfl) r) := by
  have he :
      TauCeti.localHomologyMap rationalCoefficients (ContinuousMap.subtypeVal U)
        (S := Subtype.val ⁻¹' K) (T := K) (Set.Subset.rfl) r =
      TopPair.singularHomologyMap (TopPair.excisionMap (X := TopCat.of X) U Kᶜ)
        rationalCoefficients r := by
    unfold TauCeti.localHomologyMap
    exact congrArg (fun f => TopPair.singularHomologyMap f rationalCoefficients r)
      (TopPair.hom_ext_of_fst _ rfl)
  rw [he]
  exact TopPair.isIso_singularHomologyMap_excisionMap_of_isClosed_subset
    rationalCoefficients hU hK hKU r

variable (E : Type) [NormedAddCommGroup E]

def northRay : Set (suspendedFiber E) :=
  {p | p.val.1 = 0 ∧ 0 < p.val.2}

def positivePole : Set (suspendedFiber E) := {p | 0 < p.val.2}

theorem northRay_compl :
    (northRay E)ᶜ = polarSide E (-1) := by
  ext p
  change ¬ (p.val.1 = 0 ∧ 0 < p.val.2) ↔
    p.val.1 ≠ 0 ∨ 0 < -1 * p.val.2
  constructor
  · intro h
    by_cases hv : p.val.1 = 0
    · right
      have hr : p.val.2 ≠ 0 := p.property.resolve_left (not_not.mpr hv)
      have hnp : ¬ 0 < p.val.2 := fun hp => h ⟨hv,hp⟩
      have hneg : p.val.2 < 0 := lt_of_le_of_ne (le_of_not_gt hnp) hr
      linarith
    · exact Or.inl hv
  · intro h h'
    rcases h with hv | hr
    · exact hv h'.1
    · linarith [h'.2]

theorem northRay_closed : IsClosed (northRay E) := by
  have he := congrArg (fun s : Set (suspendedFiber E) => sᶜ) (northRay_compl E)
  rw [compl_compl] at he
  rw [he]
  exact (polarSide_open E (-1)).isClosed_compl

theorem positivePole_open : IsOpen (positivePole E) :=
  isOpen_lt continuous_const continuous_subtypeVal.snd

def northPositive : C(E,positivePole E) :=
  ⟨fun v => ⟨⟨(v,1),Or.inr one_ne_zero⟩,show (0 : ℝ) < 1 from zero_lt_one⟩,
    ((continuous_id.prodMk continuous_const).subtype_mk _).subtype_mk _⟩

def positiveProjection : C(positivePole E,E) :=
  ⟨fun p => p.val.val.1,(continuous_subtypeVal.comp continuous_subtypeVal).fst⟩

def northFiber : C(E,suspendedFiber E) :=
  (ContinuousMap.subtypeVal (positivePole E)).comp (northPositive E)

abbrev positiveNorthSupport : Set (positivePole E) :=
  Subtype.val ⁻¹' northRay E

theorem northPositive_support :
    northPositive E ⁻¹' positiveNorthSupport E ⊆ ({0} : Set E) := by
  intro v hv
  exact Set.mem_singleton_iff.mpr hv.1

theorem positiveProjection_support :
    positiveProjection E ⁻¹' ({0} : Set E) ⊆ positiveNorthSupport E := by
  intro p hp
  exact ⟨Set.mem_singleton_iff.mp hp,p.property⟩

theorem northFiber_support :
    northFiber E ⁻¹' northRay E ⊆ ({0} : Set E) :=
  northPositive_support E

theorem positive_north_homotopy :
    ∃ F : ((northPositive E).comp (positiveProjection E)).Homotopy
      (ContinuousMap.id (positivePole E)),
      ∀ (t : I) (q : positivePole E), (F (t,q)).val.val.1 = q.val.val.1 := by
  let f := fun q : I × positivePole E =>
    (q.2.val.val.1,(1-q.1.val) + q.1.val*q.2.val.val.2)
  have ht : Continuous (fun q : I × positivePole E => q.1.val) :=
    continuous_subtypeVal.comp continuous_fst
  have hp : Continuous (fun q : I × positivePole E => q.2.val.val) :=
    continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
  have hf : Continuous f :=
    hp.fst.prodMk ((continuous_const.sub ht).add (ht.mul hp.snd))
  have hpos (q : I × positivePole E) : 0 < (f q).2 := by
    have hq : 0 < q.2.val.val.2 := q.2.property
    by_cases h : q.1.val = 1
    · simpa [f,h] using hq
    · have h₁ : 0 < 1-q.1.val := sub_pos.mpr (lt_of_le_of_ne q.1.property.2 h)
      exact add_pos_of_pos_of_nonneg h₁ (mul_nonneg q.1.property.1 hq.le)
  let F := fun q : I × positivePole E =>
    (⟨⟨f q,Or.inr (hpos q).ne'⟩,hpos q⟩ : positivePole E)
  have hF : Continuous F := (hf.subtype_mk _).subtype_mk _
  refine ⟨{ toFun := F
            continuous_toFun := hF
            map_zero_left := ?_
            map_one_left := ?_ }, ?_⟩
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    change f (0,p) = (p.val.val.1,1)
    simp [f]
  · intro p
    apply Subtype.ext
    apply Subtype.ext
    change f (1,p) = p.val.val
    simp [f]
  · intro t q
    rfl

theorem local_identity_map {X : Type} [TopologicalSpace X] (K : Set X) (r : ℕ) :
    TauCeti.localHomologyMap rationalCoefficients (ContinuousMap.id X)
        (S := K) (T := K) (fun _ h => h) r = 𝟙 _ :=
  (TauCeti.localHomologyMap_id rationalCoefficients (S := K) (T := K)
    (fun _ h => h) r).trans
      (TauCeti.localHomologyRestriction_refl rationalCoefficients K r)

/-- Local homology on the positive-height part is that at the zero
of the vector space, because the height coordinate retracts to 1. -/
theorem northPositive_localIso (r : ℕ) :
    IsIso (TauCeti.localHomologyMap rationalCoefficients (northPositive E)
      (northPositive_support E) r) := by
  let i := TauCeti.localHomologyMap rationalCoefficients (northPositive E)
    (northPositive_support E) r
  let p := TauCeti.localHomologyMap rationalCoefficients (positiveProjection E)
    (positiveProjection_support E) r
  have h₁ : i ≫ p = 𝟙 _ := by
    dsimp [i,p]
    rw [TauCeti.localHomologyMap_comp]
    have he : (positiveProjection E).comp (northPositive E) = ContinuousMap.id E := by
      ext v
      rfl
    rw [TauCeti.localHomologyMap_congr rationalCoefficients he]
    exact local_identity_map ({0} : Set E) r
  have h₂ : p ≫ i = 𝟙 _ := by
    dsimp [i,p]
    rw [TauCeti.localHomologyMap_comp]
    obtain ⟨F,hF⟩ := positive_north_homotopy E
    have he : ∀ t : I, ∀ q : positivePole E,
        q ∉ positiveNorthSupport E → F (t,q) ∉ positiveNorthSupport E := by
      intro t q hq h
      exact hq ⟨(hF t q).symm.trans h.1,q.property⟩
    rw [TauCeti.localHomologyMap_eq_of_homotopy rationalCoefficients F he _
      (fun _ h => h) r]
    exact local_identity_map (positiveNorthSupport E) r
  exact ⟨⟨p,h₁,h₂⟩⟩

theorem northFiber_localIso (r : ℕ) :
    IsIso (TauCeti.localHomologyMap rationalCoefficients (northFiber E)
      (northFiber_support E) r) := by
  let := northPositive_localIso E r
  let := local_excision_subtype (positivePole E) (northRay E)
    (positivePole_open E) (northRay_closed E) (fun _ h => h.2) r
  change IsIso (TauCeti.localHomologyMap rationalCoefficients
    ((ContinuousMap.subtypeVal (positivePole E)).comp (northPositive E)) _ r)
  rw [← TauCeti.localHomologyMap_comp rationalCoefficients (northPositive E)
    (ContinuousMap.subtypeVal (positivePole E)) (northPositive_support E)
    (show (ContinuousMap.subtypeVal (positivePole E)) ⁻¹' northRay E ⊆ positiveNorthSupport E
      from Set.Subset.rfl) r]
  infer_instance

end KingWalterExperiment
