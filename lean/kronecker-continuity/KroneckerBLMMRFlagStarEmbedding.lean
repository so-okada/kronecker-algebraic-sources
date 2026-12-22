import KroneckerBLMMRFlagStarIdentification
import StableQuotientTopology

/-!
# A closed embedding into the auxiliary stable quotient

The image consists exactly of the stable orbits containing a tuple
with the prescribed inclusions on all legs. This is the quotient
topology inherited from the full auxiliary stable moduli space.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace BLMMRPrimitive.Flags
open Topology KroneckerCanonicalStableOrbit KroneckerStableOrbitEuler
open KroneckerRingQuiverFamilies
open KroneckerFiniteQuiverHom (Stable)

variable {m : ℕ} {R : Finset Label} {θ : Parameter}

abbrev StarQuotient (m : ℕ) (θ : Parameter) (R : Finset Label) :=
  space (testSource m θ) (testTarget m θ) (testDim θ R) (starWeight θ)

abbrev FullFlags (m : ℕ) (θ : Parameter) (R : Finset Label) :=
  {A : Blocks m R R | θ.Stable A}

def starClass (hp : ∀ i ∈ θ.steps, 0 < θ.coeff i)
    (a : FullFlags m θ R) : StarQuotient m θ R :=
  project (testSource m θ) (testTarget m θ) (testDim θ R) (starWeight θ)
    ⟨testFamily θ a.val,stable_testFamily hp a.property⟩

theorem starClass_eq (he : θ.steps = R) (hp : ∀ i ∈ θ.steps, 0 < θ.coeff i)
    (a b : FullFlags m θ R) :
    starClass hp a = starClass hp b ↔ FilteredIso a.val b.val := by
  unfold starClass
  rw [project_eq_iff]
  exact (complex_orbit_iff_iso (testSource m θ) (testTarget m θ) (testDim θ R)
    (testFamily θ a.val) (testFamily θ b.val)).trans (test_iso_iff he)

theorem continuous_starClass (m : ℕ) (R : Finset Label)
    (hp : ∀ i ∈ θ.steps, 0 < θ.coeff i) : Continuous (starClass (m := m) (R := R) hp) :=
  (project_continuous (testSource m θ) (testTarget m θ) (testDim θ R) (starWeight θ)).comp
    (((continuous_testFamily θ).comp continuous_subtypeVal).subtype_mk _)

def starEmbedding (m : ℕ) (he : θ.steps = R) (hp : ∀ i ∈ θ.steps, 0 < θ.coeff i) :
    orbit (FullFlags m θ R) → StarQuotient m θ R :=
  Quotient.lift (starClass hp) (fun a b h => (starClass_eq he hp a b).mpr h)

theorem starEmbedding_closed (m : ℕ) (hr : R.Nonempty)
    (he : θ.steps = R) (hp : ∀ i ∈ θ.steps, 0 < θ.coeff i)
    (hb : θ.wt (⊤ : Spaces R) = 0)
    (hn : ∀ U : Spaces R, U ≠ ⊥ → U ≠ ⊤ → θ.wt U ≠ 0) :
    IsClosedEmbedding (starEmbedding m he hp) := by
  let : CompactSpace (orbit (FullFlags m θ R)) := compact_filtered m θ hr he hp hb hn
  let : T2Space (StarQuotient m θ R) := KingDimcaExperiment.stableOrbit_t2Space
    (testSource m θ) (testTarget m θ) (testDim θ R) (starWeight θ)
  have hc : Continuous (starEmbedding m he hp) := by
    unfold starEmbedding
    apply Continuous.quotient_lift
    exact continuous_starClass m R hp
  refine .of_continuous_injective_isClosedMap hc ?_ (fun s hs => (hs.isCompact.image hc).isClosed)
  intro x y
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective y
  exact fun h => Quotient.sound ((starClass_eq he hp a b).mp h)

def normalizedClasses (m : ℕ) (θ : Parameter) (R : Finset Label) : Set (StarQuotient m θ R) :=
  {x | ∃ (A : Blocks m R R) (h : Stable (starWeight θ) (starRep (testFamily θ A))),
    project (testSource m θ) (testTarget m θ) (testDim θ R) (starWeight θ)
      ⟨testFamily θ A,h⟩ = x}

theorem starEmbedding_range (m : ℕ) (he : θ.steps = R) (hp : ∀ i ∈ θ.steps, 0 < θ.coeff i) :
    Set.range (starEmbedding m he hp) = normalizedClasses m θ R := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective y
    exact ⟨a.val,stable_testFamily hp a.property,rfl⟩
  · rintro ⟨A,h,rfl⟩
    exact ⟨Quotient.mk (orbitRel (FullFlags m θ R)) ⟨A,(test_stable_iff hp).mp h⟩,rfl⟩

theorem regular_identification (m : ℕ) {L : Finset Label} {w : Label → ℚ} {x : ℚ}
    (hw : Decreasing L w) (hg : Generic L w) (hx : x ∉ times L w) (hr : R ∈ family L) :
    ∃ θ : Parameter, θ.steps = R ∧ IsClosed (normalizedClasses m θ R) ∧
      Nonempty (orbit (locus m w x R) ≃ₜ normalizedClasses m θ R) := by
  obtain ⟨θ,he,hp,hb,hn,hθ⟩ := regular_parameter hw hg hx hr
  have hs : locus m w x R = FullFlags m θ R := Set.ext fun A => (hθ m A).symm
  have h := starEmbedding_closed m (mem_family.mp hr).2 he hp hb hn
  refine ⟨θ,he,?_⟩
  rw [hs,← starEmbedding_range m he hp]
  exact ⟨h.isClosed_range,⟨h.isEmbedding.toHomeomorph⟩⟩

end BLMMRPrimitive.Flags
end
