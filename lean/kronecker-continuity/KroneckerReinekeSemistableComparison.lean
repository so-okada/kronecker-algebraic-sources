import KroneckerReinekeCompactComparison
import KingWalterSection

/-! Acyclic data of arbitrary dimension. Compactness is used on the set
of approximate minima, allowing strictly semistable boundary points.
The only GIT hypothesis on the matrices is a homogeneous separation test.

For the stable quotient in Reineke (2008), §3.5, `analytic_projection`
establishes the open quotient and orbit fibres in ratio coordinates.
KroneckerReinekeProjBundle transfers these properties to the Proj image. -/

noncomputable section
set_option autoImplicit false

namespace Reineke.Coordinates
open Topology Set KroneckerPublishedModuli KroneckerStableOrbitEuler
open KroneckerRingQuiverFamilies KroneckerFiniteQuiverHom
open KingWalterExperiment
open scoped Matrix.Norms.Elementwise

variable {D : Datum}

abbrev Semi (D : Datum) (A : Ambient D) : Prop :=
  Semistable D.weight (toRepresentation D.source D.target D.dimension A)

/-- For a stable M and a semistable A outside its orbit, two forms of the
same positive degree suffice. The numerator vanishes at M and is nonzero
at A. The denominator must be nonzero only at M. -/
def SeparatesSemistable (D : Datum) : Prop :=
  ∀ (M : Matrices D) (A : Ambient D), Semi D A →
    (¬ ∃ g : Gauge D.dimension ℂ, gauge D.source D.target D.dimension g M.val = A) →
    ∃ r : Ratio D, readForm r.den M ≠ 0 ∧ readForm r.num M = 0 ∧
      value (D := D) r.num.poly A ≠ 0

/-- Cleared coordinate equations avoid any division at a possible limit. -/
def Consistent (y : target D) (A : Ambient D) : Prop :=
  ∀ (r : Ratio D) (z : ℂ), (r,z) ∈ records y →
    value (D := D) r.num.poly A = z * value (D := D) r.den.poly A

theorem consistent_self (M : Matrices D) : Consistent (project M) M.val := by
  intro r z h
  exact (div_eq_iff h.1).mp h.2

theorem gauge_of_consistent (H : SeparatesSemistable D)
    (M : Matrices D) (A : Ambient D) (hA : Semi D A) (hc : Consistent (project M) A) :
    ∃ g : Gauge D.dimension ℂ, gauge D.source D.target D.dimension g M.val = A := by
  by_contra hn
  obtain ⟨r,hd,hz,hnz⟩ := H M A hA hn
  have e : (r,(0 : ℂ)) ∈ records (project M) :=
    ⟨hd, by change readForm r.num M / readForm r.den M = 0; rw [hz,zero_div]⟩
  exact hnz ((hc r 0 e).trans (zero_mul _))

theorem continuous_ambient (D : Datum) (f : MvPolynomial (Entry D) ℂ) :
    Continuous (value (D := D) f) := by
  have h : Continuous (entries (D := D)) := by
    apply continuous_pi
    intro k
    exact (continuous_apply k.1).matrix_elem k.2.1 k.2.2
  exact (MvPolynomial.continuous_eval f).comp h

/-- Closedness is relative to the independently generated coordinate topology. -/
theorem closed_consistency (D : Datum) :
    IsClosed {p : target D × Ambient D | Consistent p.1 p.2} := by
  rw [← isOpen_compl_iff]
  apply isOpen_prod_iff.mpr
  intro y A h
  change ¬ ∀ (r : Ratio D) (z : ℂ), (r,z) ∈ records y →
    value (D := D) r.num.poly A = z * value (D := D) r.den.poly A at h
  push Not at h
  obtain ⟨r,z,hz,hne⟩ := h
  let B := {p : ℂ × Ambient D |
    value (D := D) r.num.poly p.2 ≠ p.1 * value (D := D) r.den.poly p.2}
  have hb : IsOpen B := isOpen_ne_fun ((continuous_ambient D r.num.poly).comp continuous_snd)
    (continuous_fst.mul ((continuous_ambient D r.den.poly).comp continuous_snd))
  obtain ⟨W,V,hw,hv,hm,ha,hsub⟩ := isOpen_prod_iff.mp hb z A hne
  refine ⟨test r W,V,coordinate_open r W hw,hv,⟨z,hm,hz⟩,ha,?_⟩
  rintro ⟨x,N⟩ ⟨⟨w,hw',hx⟩,hn⟩ hc
  exact (hsub (show (w,N) ∈ W ×ˢ V from ⟨hw',hn⟩)) (hc r w hx)

/-- The compact set may contain strictly semistable representatives. -/
theorem minimum_semistable (ha : Acyclic D) (hb : Balanced D)
    (A : Ambient D) (hA : A ∈ minimumSet D) : Semi D A := by
  refine ⟨hb, ?_⟩
  intro U _ _
  obtain ⟨W⟩ := KingDimcaExperiment.subrep_hasMatrixWitness D.source D.target D.dimension A U
  exact minimum_weight_nonpos D ha hA W

theorem gauge_invariance (M N : Matrices D)
    (h : orbitRel D.source D.target D.dimension D.weight M N) : project M = project N := by
  obtain ⟨g,hg⟩ := h
  have e : KroneckerGaugeStableHomeomorphism.homeomorph
      D.source D.target D.dimension D.weight g M = N := Subtype.ext hg
  exact (invariant_project D M g).symm.trans (congrArg project e)

/-- Project the closed incidence with the complement of an ambient open
set along the compact factor. This does not require the stable locus in
the compact set to be closed. -/
theorem closed_bad (D : Datum) (U : Set (Ambient D)) (hU : IsOpen U) :
    IsClosed {y : target D | ∃ A ∈ minimumSet D, A ∉ U ∧ Consistent y A} := by
  let : CompactSpace (minimumSet D) := isCompact_iff_compactSpace.mp (minimumSet_compact D)
  let B := {p : target D × minimumSet D | p.2.val ∉ U ∧ Consistent p.1 p.2.val}
  have hc : IsClosed B :=
    (hU.isClosed_compl.preimage (continuous_subtypeVal.comp continuous_snd)).inter
      ((closed_consistency D).preimage
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  have e : Prod.fst '' B = {y : target D | ∃ A ∈ minimumSet D, A ∉ U ∧ Consistent y A} := by
    ext y
    constructor
    · rintro ⟨⟨x,A⟩,h,rfl⟩
      exact ⟨A.val,A.property,h⟩
    · rintro ⟨A,hA,h⟩
      exact ⟨(y,⟨A,hA⟩),h,rfl⟩
  rw [← e]
  exact isClosedMap_fst_of_compactSpace B hc

theorem semistable_quotient (ha : Acyclic D) (hb : Balanced D) (H : SeparatesSemistable D) :
    IsQuotientMap (project (D := D)) := by
  rw [isQuotientMap_iff]
  refine ⟨.of_isOpen_preimage_iff_isOpen fun W =>
    ⟨fun hw => ?_, fun h => h.preimage (continuous_project D)⟩, surjective_project D⟩
  obtain ⟨U,hu,he⟩ := isOpen_induced_iff.mp hw
  have hu' (M : Matrices D) : M.val ∈ U ↔ project M ∈ W := Set.ext_iff.mp he M
  have eqn : Wᶜ = {y : target D | ∃ A ∈ minimumSet D, A ∉ U ∧ Consistent y A} := by
    ext y
    obtain ⟨M,rfl⟩ := surjective_project D y
    constructor
    · intro hn
      obtain ⟨g,hg⟩ := meets_minimumSet D ha M.val (stable_cost_bound D ha M.property)
      let N : Matrices D := KroneckerGaugeStableHomeomorphism.homeomorph
        D.source D.target D.dimension D.weight g M
      have e : project N = project M := invariant_project D M g
      refine ⟨N.val,hg,fun h => hn (e ▸ (hu' N).mp h),?_⟩
      rw [← e]
      exact consistent_self N
    · rintro ⟨A,hA,hn,hc⟩ hm
      obtain ⟨g,hg⟩ := gauge_of_consistent H M A (minimum_semistable ha hb A hA) hc
      let N : Matrices D := KroneckerGaugeStableHomeomorphism.homeomorph
        D.source D.target D.dimension D.weight g M
      have e : N.val = A := hg
      apply hn
      rw [← e]
      exact (hu' N).mpr ((invariant_project D M g).symm ▸ hm)
  rw [← isClosed_compl_iff, eqn]
  exact closed_bad D U hu

def semistablePresentation (ha : Acyclic D) (hb : Balanced D)
    (H : SeparatesSemistable D) : Presentation D (target D) where
  project := project
  quotient := semistable_quotient ha hb H
  fibers M N := by
    refine ⟨fun he => ?_, gauge_invariance M N⟩
    apply gauge_of_consistent H M N.val (stable_implies_semistable N.property)
    rw [he]
    exact consistent_self N

/-- The analytic projection criterion for arbitrary dimensions. -/
theorem analytic_projection (ha : Acyclic D) (hb : Balanced D) (H : SeparatesSemistable D) :
    IsOpenQuotientMap (project (D := D)) ∧
      ∀ M N : Matrices D, project M = project N ↔
        ∃ g : Gauge D.dimension ℂ, gauge D.source D.target D.dimension g M.val = N.val := by
  let Q := semistablePresentation ha hb H
  exact ⟨⟨surjective_project _,continuous_project _,Reineke.presentation_open _ Q⟩,Q.fibers⟩

end Reineke.Coordinates
