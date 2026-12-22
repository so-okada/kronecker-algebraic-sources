import KroneckerBLMMRFrontier
import KroneckerBLMMRDivisibility
import KroneckerCitedGeometry

/-!
# Primitive comparison with the actual stable matrix-orbit space

The Euler characteristic below uses ordinary rational singular homology.
Its finiteness proof is the production theorem on the canonical quotient.
These statements have no geometry parameter.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive
open KroneckerCanonicalKroneckerModuli KroneckerOrdinarySingularEuler
open KroneckerCitedGeometry KroneckerAllMPublishedDatum

def topEuler (m a b : ℕ) : ℤ :=
  ordinaryEuler (space m a b) (canonicalFinite (datum m a b))

theorem topEuler_eq (m a b : ℕ) : topEuler m a b = geometry.euler (datum m a b) :=
  geometry.euler_comparison (datum m a b)

theorem canonical_of_norm {m a b : ℕ} (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hq : 13 - 6*(m : ℤ) < normValue m a b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (m : ℚ) * (topEuler m a b : ℚ) := by
  rw [topEuler_eq]
  exact primitive_of_norm geometry hm ha hb hc hq

theorem canonical_count_of_norm {m a b r s : ℕ} (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hq : 13 - 6*(m : ℤ) < normValue m a b)
    (hr : a ≤ r) (hs : b ≤ s) (hd : (r : ℤ) * b - (s : ℤ) * a = 1) :
    topEuler m a b = ((directPlus m r s a b / m : ℕ) : ℤ) := by
  have h := canonical_of_norm hm ha hb hc hq
  rw [counting_linear hm ha hb hc hr hs hd] at h
  have h' : (directPlus m r s a b : ℤ) = (m : ℤ) * topEuler m a b := by exact_mod_cast h
  have hn : (m : ℤ) ≠ 0 := by omega
  apply mul_left_cancel₀ hn
  rw [← h', ← Nat.cast_mul, Nat.mul_comm m, Nat.div_mul_cancel (directPlus_dvd m r s ha hb hc)]

theorem canonical_axis {m n : ℕ} (hm : 3 ≤ m) (hn : 0 < n) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m 1 n) = (m : ℚ) * (topEuler m 1 n : ℚ) ∧
    PowerSeries.coeff 1 (BLMMR410.witness.wall m n 1) = (m : ℚ) * (topEuler m n 1 : ℚ) := by
  rw [topEuler_eq,topEuler_eq]
  exact ⟨primitive_one_left geometry hm hn,primitive_one_right geometry hm hn⟩

theorem canonical_frontier {m : ℕ} (hm : 3 ≤ m) :
    (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → 13 - 6*(m : ℤ) ≤ normValue m a b →
      PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (m : ℚ) * (topEuler m a b : ℚ)) ↔
      (topEuler m 2 3 : ℚ) = firstCore m := by
  simp only [topEuler_eq]
  exact frontier_iff geometry hm

end BLMMRPrimitive
end
