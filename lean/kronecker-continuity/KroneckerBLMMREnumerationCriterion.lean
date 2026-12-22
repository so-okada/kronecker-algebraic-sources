import KroneckerBLMMRCanonical

/-!
# An exact criterion for finite enumeration

The forward implication uses the count field of the isolated production
structure on a strict determinant-one frame. Thus an arbitrary witness
gives the same primitive coefficient. The reverse implication uses
reflection descent and the independent comparison for an axis.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive
open KroneckerFiniteCoefficientIntegration KroneckerScopedModuli KroneckerAllMPublishedDatum
open KroneckerSourcePartitionSums KroneckerPublishedEnumerationApplication
open KroneckerDyck KroneckerSourceMaximalPath

theorem compared_of_enumeration {G : Geometry} (E : FiniteEnumeration G)
    {m a b : ℕ} (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    Compared G m a b := by
  obtain ⟨r,s,hr,hs,hd⟩ := strict_frame ha hb hc
  have hdet : (a : ℤ) * s - (b : ℤ) * r = -(Nat.gcd a b : ℕ) := by
    rw [hc.gcd_eq_one]
    norm_num
    linarith
  have hmax := dyck_maximal (ha.trans hr) (hb.trans hs)
  unfold Compared
  rw [counting_linear hm ha hb hc hr.le hs.le hd, ← E.primitive_euler m a b hm ha hb hc]
  refine (incoming_partition_enumeration m (r+s) a b (pathShape r s)).symm.trans ?_
  unfold partitionSum
  apply Finset.sum_congr rfl
  intro P _
  rw [E.count a b r s (pathShape r s) ha hb hr.le hs.le hmax hdet P]

theorem compared_iff_canonical (G : Geometry) (m a b : ℕ) :
    Compared G m a b ↔
      PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (m : ℚ) * (topEuler m a b : ℚ) := by
  unfold Compared
  rw [← G.euler_comparison]
  exact Iff.rfl

theorem finite_enumeration_iff_core (G : Geometry) :
    Nonempty (FiniteEnumeration G) ↔
      ∀ m a b : ℕ, 3 ≤ m → 2 ≤ a → a < b → a.Coprime b → 2*b ≤ m*a →
        PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (m : ℚ) * (topEuler m a b : ℚ) := by
  constructor
  · rintro ⟨E⟩ m a b hm ha hab hc _
    exact (compared_iff_canonical G m a b).mp
      (compared_of_enumeration E hm (by omega) (by omega) hc)
  · intro h
    apply finite_enumeration_of_comparison
    intro m a b r s hm ha hb hc hr hs hd
    have H : Compared G m a b := by
      refine compared_of_core G hm (fun _ => True) ?_ a b ha hb hc trivial
      intro u v hu huv hc' ht _
      exact (compared_iff_canonical G m u v).mpr (h m u v hm hu huv hc' ht)
    have hx : G.euler (datum m a b) = G.euler (datum m b a) := by
      rw [← G.euler_comparison, ← G.euler_comparison]
      exact KroneckerExchangeEuler.euler_eq m a b _ _
    unfold Compared at H
    rw [coefficient_eq_computed hm ha hb hc hr hs hd, hx] at H
    exact_mod_cast H

end BLMMRPrimitive
end
