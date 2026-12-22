import KroneckerRWCyclicModel
import KroneckerRWCyclicComparison
import KroneckerRWCyclicDetection
import KroneckerRWEulerReduction
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Nat.Prime.Infinite

/-! Ordinary Euler localization for the weighted one-parameter action.
For each sufficiently large prime the same integer difference is a multiple
of that prime. No compactness or coprimality hypothesis is imposed on the
stable moduli space. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TorusLocalization
open Set KroneckerPublishedModuli KroneckerAbelianCover KingDimcaExperiment
open KroneckerFiniteEnumerationSourceSplit

variable (D : Datum) (w : D.A → ℤ)

theorem euler_congruence (hd : Nonzero D) {n : ℤ} (h : HasEuler ↥(fixed D w) n)
    {p : ℕ} (hp : p.Prime) (hl : detectionBound D w < p) :
    (p : ℤ) ∣ chi D - n := by
  let : Fact p.Prime := ⟨hp⟩
  let q := Units.mk0 _ ((Complex.isPrimitiveRoot_exp p hp.ne_zero).ne_zero hp.ne_zero)
  have hq : IsPrimitiveRoot (q.val : ℂ) p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hpow : q ^ p = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val,Units.val_one]
    exact hq.pow_eq_one)
  obtain ⟨J,tJ,E,hE,hs,he⟩ := cyclic_model D w q hpow
  have eq (a : ZMod p) (x : canonical D) :
      E (act D w (q ^ a.val) x) = Cyclic.shift a (E x) := he a x
  have hi : Cyclic.Invariant (range E) := by
    intro a y
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨_,(eq (-a) x).trans (by rw [hx,Cyclic.shift_add,neg_add_cancel,Cyclic.shift_zero])⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,eq a x⟩
  let i := hE.toIsEmbedding.toHomeomorph
  let B := zeroSet (Cyclic.step p J) (range E)
  have heq (x : canonical D) : x ∈ fixed D w ↔ (i x).val ∈ B := by
    rw [fixed_eq_primitive D w (positive_vertex hd) hq hl]
    have h1 := eq 1 x
    rw [ZMod.val_one'' hp.ne_one,pow_one] at h1
    change act D w q x = x ↔ E x ∈ range E ∧ dist (E x) (Cyclic.shift 1 (E x)) = 0
    rw [← h1,dist_eq_zero,hE.injective.eq_iff]
    exact ⟨fun a => ⟨mem_range_self _,a.symm⟩,fun a => a.2.symm⟩
  let e : ↥(fixed D w) ≃ₜ B :=
    (i.subtype heq).trans (subsetCarrierHomeomorph B (range E) inter_subset_left).symm
  exact Cyclic.congruence hE.isClosed_range hs hi
    (HasEuler.transfer i.symm (canonical_hasEuler D)) (HasEuler.transfer e.symm h)

theorem euler_fixed (hd : Nonzero D) : EulerFixed D w := by
  let Q : TypedQuiver := ⟨D.V,D.A,D.source,D.target⟩
  let n := @gradedSum Q D.vertices D.arrows w D.weight D.dimension
  have hn : HasEuler ↥(fixed D w) n :=
    @fixed_hasEuler Q D.vertices D.arrows w D.weight D.dimension hd
  obtain ⟨p,hle,hp⟩ := Nat.exists_infinite_primes
    (max (detectionBound D w) (chi D - n).natAbs + 1)
  have hdiv := euler_congruence D w hd hn hp (by omega)
  have he : chi D = n := sub_eq_zero.mp
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega))
  rw [EulerFixed,he]
  exact hn

theorem torus_euler : TorusEuler := fun D w _ _ hd => euler_fixed D w hd

theorem weighted_localization : WeightedLocalization := weighted_of_euler torus_euler

/-- No primitivity or lower bound of three on the arrow count is needed
for positive dimension totals and a positive number of arrows. -/
theorem rw_positive_totals (G : KroneckerScopedModuli.Geometry)
    (m a b : ℕ) [NeZero m] (ha : 0 < a) (hb : 0 < b) :
    bipartiteSum m a b = (m : ℤ) * G.euler (KroneckerAllMPublishedDatum.datum m b a) :=
  rw_all_dimensions weighted_localization G m a b ha hb

theorem rw_theorem_12_1 (G : KroneckerScopedModuli.Geometry) : RWTheorem121 G :=
  rw_of_torus_euler torus_euler G

end TorusLocalization

namespace KroneckerFiniteEnumerationSourceSplit
open KroneckerScopedModuli

/-- The equal-length specialization, with the production name and type. -/
theorem reineke_weist_theorem_12_1 (G : Geometry) : RWTheorem121 G :=
  TorusLocalization.rw_theorem_12_1 G

end KroneckerFiniteEnumerationSourceSplit
