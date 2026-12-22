import KroneckerBLMMRCanonicalFrame
import KroneckerFiniteCoefficientIntegration

/-! A concrete series and uniqueness on primitive rays for the production
interface. In particular, the geometric assertion is invariant under the
choice of a witness to the combinatorial assertion. -/
noncomputable section
set_option autoImplicit false
namespace BLMMR410.Canonical
open KroneckerFiniteEnumerationSourceSplit KroneckerSourcePartitionSums
open KroneckerPublishedEnumerationApplication KroneckerSourceMaximalPath
open scoped BigOperators

def series (m a b : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 1 else
    ∑ P : Nat.Partition (k*a) × Nat.Partition (k*b),
      (count (k*a) (k*b) P : ℚ) *
        sigWeight (incoming m).coeff (incoming m).coeff P

theorem series_constant (m a b : ℕ) : PowerSeries.constantCoeff (series m a b) = 1 := by
  simp [series]

theorem series_coeff (m a b k : ℕ) (hk : 0 < k) :
    PowerSeries.coeff k (series m a b) =
      ∑ P : Nat.Partition (k*a) × Nat.Partition (k*b),
        (count (k*a) (k*b) P : ℚ) *
          sigWeight (incoming m).coeff (incoming m).coeff P := by
  simp only [series, PowerSeries.coeff_mk, ite_eq_right hk.ne']

theorem lambda_unique (B : BLMMRTheorem410) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    B.lambda a b = count a b := by
  obtain ⟨hx,hy,hm,hd⟩ := admissible ha hb
  funext P
  exact B.count a b _ _ _ ha hb hx hy hm hd P

theorem wall_unique (B : BLMMRTheorem410) {m a b : ℕ} (hm : 3 ≤ m) (ha : 0 < a)
    (hb : 0 < b) (hc : a.Coprime b) : B.wall m a b = series m a b := by
  ext k
  by_cases hk : k = 0
  · subst k
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (B.constant m a b).trans (series_constant m a b).symm
  · have hk' := Nat.pos_of_ne_zero hk
    rw [B.expansion m a b k hm ha hb hc hk', series_coeff _ _ _ _ hk',
      lambda_unique B (Nat.mul_pos hk' ha) (Nat.mul_pos hk' hb)]

/-- No functional equation is assumed in this equivalence. -/
theorem geometric_iff (B C : BLMMRTheorem410) : BLMMRTheorem32 B ↔ BLMMRTheorem32 C := by
  have aux (U V : BLMMRTheorem410) (h : BLMMRTheorem32 U) : BLMMRTheorem32 V := by
    intro m a b hm ha hb hc
    rw [wall_unique V hm ha hb hc, ← wall_unique U hm ha hb hc]
    exact h m a b hm ha hb hc
  exact ⟨aux B C, aux C B⟩

end BLMMR410.Canonical
