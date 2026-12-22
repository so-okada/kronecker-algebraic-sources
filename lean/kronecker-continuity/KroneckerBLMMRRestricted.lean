import KroneckerBLMMRFlagComparison
import KroneckerBLMMROuterRange

/-!
# Restricting the geometric input

On and beyond the two arrow bounds we compare the coefficient
with ordinary singular homology directly.
In every other case one labelled support and one generic set of
weights suffice. The data may depend on the dimension vector.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerScopedModuli KroneckerAllMPublishedDatum
open KroneckerFiniteCoefficientIntegration

def NeedsComparison (m a b : ℕ) : Prop :=
  a < m * b ∧ b < m * a

def HomologyAt (m a b : ℕ) : Prop :=
  ∃ (L : Finset Label) (l k : List Label) (w : Label → ℚ),
    size false L = a ∧ size true L = b ∧ Arm false L l ∧ Arm true L k ∧
    Decreasing L w ∧ Generic L w ∧ FibreCalculation m a b L ∧ WallCalculations m L w

def RestrictedHomology : Prop :=
  ∀ m a b : ℕ, 3 ≤ m → 0 < a → 0 < b → a.Coprime b →
    NeedsComparison m a b → HomologyAt m a b

theorem FlagHomology.restrict (h : FlagHomology) : RestrictedHomology := by
  intro m a b hm ha hb hc _
  obtain ⟨L,l,k,h₁,h₂,hl,hk⟩ := arms_exist a b
  obtain ⟨w,hw,hg⟩ := generic_exists L
  obtain ⟨hf,hW⟩ := h m a b hm ha hb hc L h₁ h₂
  exact ⟨L,l,k,w,h₁,h₂,hl,hk,hw,hg,hf,hW w hw hg⟩

theorem primitive_of_bound (G : Geometry) {m a b : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (h : ¬ NeedsComparison m a b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) =
      (m : ℚ) * (G.euler (datum m a b) : ℚ) := by
  by_cases h₁ : a < m*b
  · have h₂ : m*a ≤ b := le_of_not_gt (fun h' => h ⟨h₁,h'⟩)
    rcases h₂.eq_or_lt with he | hl
    · have hdiv : a ∣ Nat.gcd a b :=
        Nat.dvd_gcd (dvd_refl a) (by rw [← he]; exact dvd_mul_left a m)
      rw [hc.gcd_eq_one] at hdiv
      have he' : a = 1 := Nat.eq_one_of_dvd_one hdiv
      subst a
      rw [mul_one] at h₂
      exact primitive_one_beyond G hm h₂
    · exact primitive_outside_sink G hm ha hb hc hl
  · have h₂ := le_of_not_gt h₁
    rcases h₂.eq_or_lt with he | hl
    · have hdiv : b ∣ Nat.gcd a b :=
        Nat.dvd_gcd (by rw [← he]; exact dvd_mul_left b m) (dvd_refl b)
      rw [hc.gcd_eq_one] at hdiv
      have he' : b = 1 := Nat.eq_one_of_dvd_one hdiv
      subst b
      rw [mul_one] at h₂
      exact primitive_beyond_one G hm h₂
    · exact primitive_outside G hm ha hb hc hl

theorem primitive_of_restricted (G : Geometry) (h : RestrictedHomology) {m a b : ℕ}
    (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) =
      (m : ℚ) * (G.euler (datum m a b) : ℚ) := by
  by_cases hn : NeedsComparison m a b
  · obtain ⟨L,l,k,w,h₁,h₂,hl,hk,hw,hg,hf,hW⟩ := h m a b hm ha hb hc hn
    exact primitive_coefficient_at G hm ha hb hc h₁ h₂ hl hk hw hg hf hW
  · exact primitive_of_bound G hm ha hb hc hn

theorem finite_enumeration_of_restricted (G : Geometry) (h : RestrictedHomology) :
    Nonempty (FiniteEnumeration G) := by
  apply finite_enumeration_of_comparison
  intro m a b r s hm ha hb hc hr hs hd
  have he := primitive_of_restricted G h hm ha hb hc
  have hx : G.euler (datum m a b) = G.euler (datum m b a) := by
    rw [← G.euler_comparison, ← G.euler_comparison]
    exact KroneckerExchangeEuler.euler_eq m a b _ _
  rw [coefficient_eq_computed hm ha hb hc hr hs hd, hx] at he
  exact_mod_cast he

end BLMMRPrimitive.Flags
end
