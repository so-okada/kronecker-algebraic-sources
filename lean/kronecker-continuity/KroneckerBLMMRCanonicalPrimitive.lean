import KroneckerBLMMRFlagAnalyticWalls
import KroneckerBLMMRTowerProducts
import KroneckerBLMMRCanonical

/-!
# The primitive coefficient and the finite enumeration theorem

Take the flag sweep for the two full sets of labels. All chamber
changes use the analytic adapted covers. At the final parameter,
successive choices of lines produce the two factorials. The ordered
label calculation cancels these and the exchange of vertices puts
the two dimensions in the convention of the counting series.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace BLMMRPrimitive
open KroneckerCitedGeometry KroneckerFiniteCoefficientIntegration KroneckerScopedModuli
open KroneckerAllMPublishedDatum
namespace Flags

theorem flag_comparison (G : Geometry) {m a b : ℕ}
    (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) : Compared G m a b := by
  obtain ⟨L,l,k,h₁,h₂,hl,hk⟩ := arms_exist a b
  obtain ⟨w,hw,hg⟩ := generic_exists L
  have hr : L.Nonempty := Finset.card_pos.mp (by rw [card_eq_sizes,h₁,h₂]; omega)
  have hcop : (size false L).Coprime (size true L) := by rw [h₁,h₂]; exact hc
  have hf : Tower.Covers m L := fun K _ => Tower.partial_covers m K hr hcop
  have ht := hf.charts hr
  rw [h₁,h₂] at ht
  obtain ⟨V⟩ := local_values_of_law G ha hc h₁ h₂ hw hg (ht.euler G)
    (analytic_chamber_law G m hw hg)
  exact primitive_of_local_values G hm ha hb hc h₁ h₂ hl hk hw hg V

end Flags

/-- The ordinary Euler characteristic of the stable matrix-orbit space. -/
theorem canonical_primitive {m a b : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (m : ℚ) * (topEuler m a b : ℚ) := by
  rw [topEuler_eq]
  exact Flags.flag_comparison geometry hm ha hb hc

/-- A count on any allowed determinant-one frame, including the boundary. -/
theorem canonical_count {m a b r s : ℕ} (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hr : a ≤ r) (hs : b ≤ s) (hd : (r : ℤ) * b - (s : ℤ) * a = 1) :
    topEuler m a b = ((directPlus m r s a b / m : ℕ) : ℤ) := by
  have h := canonical_primitive hm ha hb hc
  rw [counting_linear hm ha hb hc hr hs hd] at h
  have h' : (directPlus m r s a b : ℤ) = (m : ℤ) * topEuler m a b := by exact_mod_cast h
  have hn : (m : ℤ) ≠ 0 := by omega
  apply mul_left_cancel₀ hn
  rw [← h', ← Nat.cast_mul, Nat.mul_comm m, Nat.div_mul_cancel (directPlus_dvd m r s ha hb hc)]

/-- The recurrence uses sink and source in this order. -/
theorem euler_comparison (G : Geometry) : EulerComparison G := by
  intro m a b r s hm ha hb hc hr hs hd
  have h := Flags.flag_comparison G hm ha hb hc
  have hx : G.euler (datum m a b) = G.euler (datum m b a) := by
    rw [← G.euler_comparison, ← G.euler_comparison]
    exact KroneckerExchangeEuler.euler_eq m a b _ _
  unfold Compared at h
  rw [coefficient_eq_computed hm ha hb hc hr hs hd,hx] at h
  exact_mod_cast h

end BLMMRPrimitive

namespace KroneckerFiniteCoefficientIntegration
open KroneckerScopedModuli

/-- Proposition 2.35. The flag calculation supplies the Euler comparison
for the frame-independent count. -/
theorem finite_enumeration (G : Geometry) : Nonempty (FiniteEnumeration G) :=
  BLMMRPrimitive.finite_enumeration_of_comparison G (BLMMRPrimitive.euler_comparison G)

end KroneckerFiniteCoefficientIntegration
end

namespace BLMMRPrimitive
open KroneckerFiniteEnumerationSourceSplit KroneckerFiniteCoefficientIntegration
open KroneckerDyck KroneckerSourceMaximalPath KroneckerCitedGeometry
open KroneckerSourcePartitionSums KroneckerPublishedEnumerationApplication

/-- This form applies even when the counting witness was chosen
nonconstructively. Only its coefficient of degree one is used. -/
theorem primitive_coefficient (B : BLMMRTheorem410) {m a b : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    PowerSeries.coeff 1 (B.wall m a b) = (m : ℚ) * (topEuler m a b : ℚ) := by
  obtain ⟨E⟩ := finite_enumeration geometry
  obtain ⟨r,s,hr,hs,hd⟩ := strict_frame ha hb hc
  have hdet : (a : ℤ) * s - (b : ℤ) * r = -(Nat.gcd a b : ℕ) := by
    rw [hc.gcd_eq_one]
    norm_num
    linarith
  have hmax := dyck_maximal (ha.trans hr) (hb.trans hs)
  let total (u v : ℕ) : ℚ :=
    ∑ P : Nat.Partition u × Nat.Partition v, (B.lambda u v P : ℚ) *
      sigWeight (incoming m).coeff (incoming m).coeff P
  have he := B.expansion m a b 1 hm ha hb hc (by decide)
  change PowerSeries.coeff 1 (B.wall m a b) = total (1 * a) (1 * b) at he
  rw [he,one_mul,one_mul,topEuler_eq,← E.primitive_euler m a b hm ha hb hc]
  unfold total
  apply Finset.sum_congr rfl
  intro P _
  rw [B.count a b r s (pathShape r s) ha hb hr.le hs.le hmax hdet P,
    E.count a b r s (pathShape r s) ha hb hr.le hs.le hmax hdet P]

theorem canonical_enumeration :
    Nonempty (FiniteEnumeration geometry) := finite_enumeration geometry

end BLMMRPrimitive
