import KroneckerReinekeAcyclicCovers
import KroneckerReinekeBipartitePartitions

/-! Restate the Euler quantities in the four published interfaces on
the analytic targets. All statements below are equivalences. They do
not require counting, localization or positivity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace Reineke.Acyclic
open KroneckerPublishedModuli KroneckerApplicationScope KroneckerOrdinarySingularEuler
open KroneckerFiniteEnumerationSourceSplit KroneckerAllMPublishedDatum
open KroneckerWeistApplicationGates KroneckerCitedGeometry
attribute [local instance] Classical.decEq Classical.propDecidable

def analyticSum (m a b : ℕ) : ℤ :=
  if h : 0 < a+b then
    ∑ P : OrderedPartition m a, ∑ Q : OrderedPartition m b,
      ordinaryEuler (King.moduli (bipartiteDatum P Q)) (Bipartite.partition_admissible P Q h)
  else 0

theorem sum_eq (m a b : ℕ) (h : 0 < a+b) : bipartiteSum m a b = analyticSum m a b := by
  rw [analyticSum,dite_eq_left h]
  exact Bipartite.sum_euler m h

def functionalEquation (m a b : ℕ) (f : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff f = 1 ∧ ∀ n : ℕ,
    PowerSeries.coeff n f = PowerSeries.coeff n
      (∏ k ∈ Finset.Icc 1 n,
        rationalPower
          (1 - (PowerSeries.X * rationalPower f
            (((m : ℚ) * m * a * b - m * a * a - m * b * b) / (m * m))) ^ k)
          (-(k : ℚ) * (analyticSum m (k * a) (k * b) : ℚ)))

theorem functional_iff (m a b : ℕ) (ha : 0 < a) (f : PowerSeries ℚ) :
    RWFunctionalEquation m a b f ↔ functionalEquation m a b f := by
  unfold RWFunctionalEquation functionalEquation
  apply and_congr_right
  intro _
  apply forall_congr'
  intro n
  apply iff_of_eq
  congr 2
  apply Finset.prod_congr rfl
  intro k hk
  have hp := Nat.mul_pos (Finset.mem_Icc.mp hk).1 ha
  rw [sum_eq m _ _ (Nat.add_pos_left hp (k*b))]

theorem blmmr_iff (B : BLMMRTheorem410) :
    BLMMRTheorem32 B ↔ ∀ m a b, 3 ≤ m → 0 < a → 0 < b → a.Coprime b →
      functionalEquation m a b (B.wall m a b) := by
  constructor
  · intro h m a b hm ha hb hc
    exact (functional_iff m a b ha _).mp (h m a b hm ha hb hc)
  · intro h m a b hm ha hb hc
    exact (functional_iff m a b ha _).mpr (h m a b hm ha hb hc)

variable (G : KroneckerScopedModuli.Geometry)
theorem rw_iff : RWTheorem121 G ↔
    ∀ (m a b k : ℕ), 3 ≤ m → 0 < a → ∀ hb : 0 < b, a.Coprime b → ∀ hk : 0 < k,
      analyticSum m (k*a) (k*b) = (m : ℤ) *
        euler (nonzero_of_source m (k*b) (k*a) (Nat.mul_pos hk hb))
          (acyclic _ _ _) (balanced _ _ _) := by
  constructor
  · intro h m a b k hm ha hb hc hk
    have e := h m a b k hm ha hb hc hk
    rw [sum_eq m _ _ (Nat.add_pos_left (Nat.mul_pos hk ha) (k*b)),
      scoped_euler G _ (nonzero_of_source m (k*b) (k*a) (Nat.mul_pos hk hb))] at e
    exact e
  · intro h m a b k hm ha hb hc hk
    rw [sum_eq m _ _ (Nat.add_pos_left (Nat.mul_pos hk ha) (k*b)),
      scoped_euler G _ (nonzero_of_source m (k*b) (k*a) (Nat.mul_pos hk hb))]
    exact h m a b k hm ha hb hc hk

def analyticLocalization : Prop :=
  ∀ a b : ℕ, Acyclic (base a b) → Connected (base a b) →
    ∀ hn : Nonzero (base a b), Balanced (base a b) →
    ∀ r : Class (base a b) → (wordCover (base a b)).V →₀ ℕ,
      (∀ q, Quotient.mk (translationSetoid (base a b)) (r q) = q) →
      euler hn (base_acyclic a b) (base_balanced a b) = ∑ᶠ q, term hn (r q)

def analyticPositive : Prop :=
  ∀ (D : Datum) [Covered D] (ha : Acyclic D) (hz : Nonzero D) (hb : Balanced D),
    Indivisible D → Nonempty (King.moduli D) → 1 ≤ euler hz ha hb

theorem weist_iff : KroneckerScopedModuli.Weist G ↔ analyticLocalization ∧ analyticPositive := by
  constructor
  · intro h
    constructor
    · intro a b ha hc hn hb r hr
      exact (localization_iff G hn r).mp (h.localization a b ha hc hn hb r hr)
    · intro D _ ha hz hb hi
      exact (scoped_positive_iff G D hz).mp (h.positive D ha hz hb hi)
  · rintro ⟨hl,hp⟩
    constructor
    · intro a b ha hc hn hb r hr
      exact (localization_iff G hn r).mpr (hl a b ha hc hn hb r hr)
    · intro D _ ha hz hb hi
      exact (scoped_positive_iff G D hz).mpr (hp D ha hz hb hi)

end Reineke.Acyclic
