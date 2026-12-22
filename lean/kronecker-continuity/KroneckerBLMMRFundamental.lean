import KroneckerBLMMRReflection
import KroneckerBLMMRExchange
import KroneckerBLMMRGrassmann
import KroneckerBLMMRFundamentalInduction
import KroneckerBLMMRFundamentalNorm
import KroneckerBLMMRRestricted
import KroneckerCanonicalReflectionEuler

/-!
# Reduction of the primitive Euler comparison to the fundamental region

The counting and topological symmetries have separate proofs. We use both
at each step of descent. A predicate on the quadratic form may restrict
the dimension vectors throughout the induction.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive
open KroneckerScopedModuli KroneckerAllMPublishedDatum
open KroneckerFiniteCoefficientIntegration

def Compared (G : Geometry) (m a b : ℕ) : Prop :=
  PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (m : ℚ) * (G.euler (datum m a b) : ℚ)

theorem compared_exchange (G : Geometry) {m a b : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (h : Compared G m b a) : Compared G m a b := by
  have he : G.euler (datum m a b) = G.euler (datum m b a) := by
    rw [← G.euler_comparison, ← G.euler_comparison]
    exact KroneckerExchangeEuler.euler_eq m a b _ _
  unfold Compared
  rw [coefficient_exchange hm ha hb hc, he]
  exact h

theorem compared_reflection (G : Geometry) {m a b : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (ht : b < m*a)
    (h : Compared G m (m*a-b) a) : Compared G m a b := by
  have he : G.euler (datum m a b) = G.euler (datum m (m*a-b) a) := by
    rw [← G.euler_comparison, ← G.euler_comparison]
    exact KroneckerCanonicalReflectionEuler.euler_eq m a b ha ht.le _ _
  unfold Compared
  rw [coefficient_reflection hm ha hb hc ht, he]
  exact h

theorem compared_of_core (G : Geometry) {m : ℕ} (hm : 3 ≤ m) (P : ℤ → Prop)
    (core : ∀ a b : ℕ, 2 ≤ a → a < b → a.Coprime b → 2*b ≤ m*a →
      P (normValue m a b) → Compared G m a b) :
    ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → P (normValue m a b) → Compared G m a b := by
  apply fundamental_induction (m := m) (fun a b => P (normValue m a b) → Compared G m a b)
  · exact fun n hn _ => primitive_one_left G hm hn
  · intro a b ha hb hc ht _
    exact Flags.primitive_of_bound G hm ha hb hc (fun u => (not_lt_of_ge ht) u.2)
  · intro a b ha hb hc ih hp
    rw [norm_exchange] at hp
    exact compared_exchange G hm ha hb hc (ih hp)
  · intro a b ha hb hc ht ih hp
    rw [norm_reflection ht.le] at hp
    exact compared_reflection G hm ha hb hc ht (ih hp)
  · intro a b ha hab hc hd
    have hne : a ≠ b := by
      intro he
      have hg := hc.gcd_eq_one
      rw [he, Nat.gcd_self] at hg
      omega
    exact core a b ha (lt_of_le_of_ne hab hne) hc hd

theorem primitive_of_norm (G : Geometry) {m a b : ℕ} (hm : 3 ≤ m) (ha : 0 < a)
    (hb : 0 < b) (hc : a.Coprime b) (hq : 13 - 6*(m : ℤ) < normValue m a b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (m : ℚ) * (G.euler (datum m a b) : ℚ) := by
  refine compared_of_core G hm (fun q => 13 - 6*(m : ℤ) < q) ?_ a b ha hb hc hq
  intro u v hu huv huv' hd h
  exact False.elim ((not_lt_of_ge (norm_core hm hu huv.le huv' hd)) h)

theorem primitive_of_first_pair (G : Geometry) {m a b : ℕ} (hm : 3 ≤ m) (ha : 0 < a)
    (hb : 0 < b) (hc : a.Coprime b) (hq : 13 - 6*(m : ℤ) ≤ normValue m a b)
    (h : Compared G m 2 3) : Compared G m a b := by
  refine compared_of_core G hm (fun q => 13 - 6*(m : ℤ) ≤ q) ?_ a b ha hb hc hq
  intro u v hu huv huv' hd h'
  obtain ⟨rfl,rfl⟩ := norm_core_eq hm hu huv.le huv' hd
    (le_antisymm (norm_core hm hu huv.le huv' hd) h')
  exact h

def FundamentalHomology : Prop :=
  ∀ m a b : ℕ, 3 ≤ m → 2 ≤ a → a < b → a.Coprime b → 2*b ≤ m*a → Flags.HomologyAt m a b

theorem primitive_of_fundamental_homology (G : Geometry) (H : FundamentalHomology)
    {m a b : ℕ} (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (m : ℚ) * (G.euler (datum m a b) : ℚ) := by
  refine compared_of_core G hm (fun _ => True) ?_ a b ha hb hc trivial
  intro u v hu huv hc' hd _
  obtain ⟨L,l,k,w,h₁,h₂,hl,hk,hw,hg,hf,hW⟩ := H m u v hm hu huv hc' hd
  exact Flags.primitive_coefficient_at G hm (by omega) (by omega) hc' h₁ h₂ hl hk hw hg hf hW

theorem finite_enumeration_of_fundamental (G : Geometry) (H : FundamentalHomology) :
    Nonempty (FiniteEnumeration G) := by
  apply finite_enumeration_of_comparison
  intro m a b r s hm ha hb hc hr hs hd
  have he := primitive_of_fundamental_homology G H hm ha hb hc
  have hx : G.euler (datum m a b) = G.euler (datum m b a) := by
    rw [← G.euler_comparison, ← G.euler_comparison]
    exact KroneckerExchangeEuler.euler_eq m a b _ _
  rw [coefficient_eq_computed hm ha hb hc hr hs hd, hx] at he
  exact_mod_cast he

end BLMMRPrimitive
end
