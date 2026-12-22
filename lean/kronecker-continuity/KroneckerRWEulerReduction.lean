import KroneckerRWFixedHomeomorphism
import KroneckerRWEulerSigma

/-! The ordinary singular Euler characteristic of the fixed locus and
the reduction to Euler localization, discharged in EulerPrime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TorusLocalization
open KroneckerAbelianCover KroneckerPublishedModuli KroneckerOrdinarySingularEuler
open KroneckerCanonicalKroneckerModuli KroneckerFiniteEnumerationSourceSplit
attribute [local instance] Classical.decEq Classical.propDecidable

theorem canonical_hasEuler (D : Datum) : HasEuler (canonical D) (chi D) :=
  ⟨(Classical.choice (KingDimcaExperiment.stable_quotient_realization D)).canonicalAdmissible,rfl⟩

theorem positive_vertex {D : Datum} (h : Nonzero D) : ∃ v, 0 < D.dimension v := by
  by_contra! he
  exact h (funext fun v => Nat.eq_zero_of_le_zero (he v))

theorem fixed_hasEuler (Q : TypedQuiver) [Fintype Q.V] [Fintype Q.A]
    (w : Q.A → ℤ) (θ : Q.V → ℤ) (δ : Q.V → ℕ) (hd : Nonzero (base Q θ δ)) :
    HasEuler ↥(fixed (base Q θ δ) w) (gradedSum Q w θ δ) := by
  apply HasEuler.transfer (fixedHomeomorph Q w θ δ (positive_vertex hd)).symm
  exact HasEuler.sigma (fun i : Index Q w θ δ => ↥(gradedSpace Q w θ i.val))
    (term Q w θ) (fun i => canonical_hasEuler (gradedDatum Q w θ i.val))

def fixedChi (Q : TypedQuiver) [Fintype Q.V] [Fintype Q.A]
    (w : Q.A → ℤ) (θ : Q.V → ℤ) (δ : Q.V → ℕ) (hd : Nonzero (base Q θ δ)) : ℤ :=
  ordinaryEuler (TopCat.of ↥(fixed (base Q θ δ) w))
    (fixed_hasEuler Q w θ δ hd).choose

theorem fixedChi_eq (Q : TypedQuiver) [Fintype Q.V] [Fintype Q.A]
    (w : Q.A → ℤ) (θ : Q.V → ℤ) (δ : Q.V → ℕ) (hd : Nonzero (base Q θ δ)) :
    fixedChi Q w θ δ hd = gradedSum Q w θ δ := (fixed_hasEuler Q w θ δ hd).choose_spec

/-- RW 12.1 on the actual fixed spaces of both actions, with no localization hypothesis. -/
theorem rw_fixed_loci (m a b : ℕ) [NeZero m] (ha : 0 < a) (hb : 0 < b) :
    (∑ P : OrderedPartition m a, ∑ Q : OrderedPartition m b,
      fixedChi (bi m) diff (character b a ∘ side) (dims P Q)
        (by rw [bi_base]; exact bi_nonzero P Q ha)) =
    (m : ℤ) * fixedChi (kr m) color (character b a) (dimension b a)
      (KroneckerAllMPublishedDatum.nonzero_of_source m b a hb) := by
  simp only [fixedChi_eq]
  exact graded_rw m a b

/-- Equality with the fixed locus for the specified action. No quiver
cover, index set or graded sum occurs in this proposition. -/
def EulerFixed (D : Datum) (w : D.A → ℤ) : Prop :=
  HasEuler ↥(fixed D w) (chi D)

def TorusEuler : Prop :=
  ∀ (D : Datum) (w : D.A → ℤ), Acyclic D → Balanced D → Nonzero D → EulerFixed D w

theorem weighted_of_euler (h : TorusEuler) : WeightedLocalization := by
  intro Q _ _ w θ δ ac bal nz
  have hh : HasEuler ↥(fixed (base Q θ δ) w) (chi (base Q θ δ)) :=
    h (base Q θ δ) w ac bal nz
  exact HasEuler.unique (X := ↥(fixed (base Q θ δ) w)) hh (fixed_hasEuler Q w θ δ nz)

theorem rw_of_torus_euler (h : TorusEuler) (G : KroneckerScopedModuli.Geometry) :
    RWTheorem121 G :=
  rw_of_weighted_localization (weighted_of_euler h) G

/-- Only the two actions used by the cyclic-sheet construction are needed. -/
theorem rw_of_two_actions (G : KroneckerScopedModuli.Geometry) (m a b : ℕ) [NeZero m]
    (ha : 0 < a) (hb : 0 < b)
    (hk : EulerFixed (base (kr m) (character b a) (dimension b a)) color)
    (hp : ∀ (P : OrderedPartition m a) (Q : OrderedPartition m b),
      EulerFixed (base (bi m) (character b a ∘ side) (dims P Q)) diff) :
    bipartiteSum m a b = (m : ℤ) * G.euler (KroneckerAllMPublishedDatum.datum m b a) := by
  have he : G.euler (KroneckerAllMPublishedDatum.datum m b a) =
      gradedSum (kr m) color (character b a) (dimension b a) :=
    (G.euler_comparison _).symm.trans (HasEuler.unique hk
      (fixed_hasEuler _ _ _ _ (KroneckerAllMPublishedDatum.nonzero_of_source m b a hb)))
  rw [he, ← graded_rw]
  unfold bipartiteSum bipartiteGradedSum
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  have hz : Nonzero (base (bi m) (character b a ∘ side) (dims P Q)) := by
    rw [bi_base]
    exact bi_nonzero P Q ha
  have he' := HasEuler.unique (hp P Q) (fixed_hasEuler _ _ _ _ hz)
  rw [bi_base] at he'
  exact he'

end TorusLocalization
