import KroneckerRWThinStability
import KroneckerExchangeEuler

/-! Reineke–Weist for a one-dimensional source or sink. This gives
nontrivial imaginary-root cases without any localization hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerFiniteEnumerationSourceSplit KroneckerScopedModuli KroneckerOrdinarySingularEuler
open KroneckerAllMPublishedDatum
attribute [local instance] Classical.decEq Classical.propDecidable
variable {m a b : ℕ}

def indicator (P : OrderedPartition m a) : ℤ := if Thin P then 1 else 0

theorem sum_indicator (m a : ℕ) :
    (∑ P : OrderedPartition m a, indicator P) = (m.choose a : ℤ) := by
  unfold indicator
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,← thin_card,
    Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem thin_euler (P : OrderedPartition m a) (Q : OrderedPartition m b)
    (ha : 0 < a) (hb : 0 < b) (h : a = 1 ∨ b = 1) :
    bipartiteEuler P Q = indicator P * indicator Q := by
  have he : a*b+1 = a+b := by rcases h with h|h <;> simp [h,Nat.add_comm]
  have hu := square_ge P
  have hv := square_ge Q
  by_cases hs : Nonempty (canonical (bipartiteDatum P Q))
  · have ht := bipartite_bound P Q ha hs
    have hP := square_eq P (by omega)
    have hQ := square_eq Q (by omega)
    let D := bipartiteDatum P Q
    let : Subsingleton (canonical D) := by
      apply KroneckerStableOrbitEuler.stableOrbit_subsingleton D.source D.target D.dimension D.weight
      change (∑ e : Fin m × Fin m, _ ) < ∑ v : Fin m ⊕ Fin m, _
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      change (∑ i, ∑ j, (Q.val j).val * (P.val i).val) < squareSum P + squareSum Q
      simp only [← Finset.sum_mul,Q.property,← Finset.mul_sum,P.property]
      rw [Nat.mul_comm b a]
      omega
    let : Nonempty (canonical D) := hs
    rw [indicator,indicator,ite_eq_left hP,ite_eq_left hQ,mul_one]
    exact ordinaryEuler_singleton (canonical D)
  · have ht : ¬(Thin P ∧ Thin Q) := by
      rintro ⟨hP,hQ⟩
      apply hs
      let D := bipartiteDatum P Q
      exact (KroneckerCanonicalStableOrbit.space_nonempty_iff D.source D.target D.dimension
        D.weight).mpr ⟨thinRep P Q,thin_stable P Q ha hb hP hQ⟩
    let : IsEmpty (canonical (bipartiteDatum P Q)) := ⟨fun x => hs ⟨x⟩⟩
    have hz : bipartiteEuler P Q = 0 := ordinaryEuler_empty _
    rw [hz]
    by_cases hP : Thin P
    · have hQ : ¬Thin Q := fun hQ => ht ⟨hP,hQ⟩
      simp [indicator,hQ]
    · simp [indicator,hP]

theorem bipartite_grassmann (m a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : a = 1 ∨ b = 1) :
    bipartiteSum m a b = (m.choose a : ℤ) * m.choose b := by
  unfold bipartiteSum
  simp only [fun P Q => thin_euler (m := m) P Q ha hb h,
    ← Finset.mul_sum, ← Finset.sum_mul, sum_indicator]

theorem rw_source_one (G : Geometry) (m a : ℕ) (ha : 0 < a) :
    bipartiteSum m a 1 = (m : ℤ) * G.euler (datum m 1 a) := by
  rw [bipartite_grassmann m a 1 ha one_pos (Or.inr rfl),
    KingWalterExperiment.euler_one_b, Nat.choose_one_right,mul_comm]

theorem rw_sink_one (G : Geometry) (m b : ℕ) (hb : 0 < b) :
    bipartiteSum m 1 b = (m : ℤ) * G.euler (datum m b 1) := by
  have he : G.euler (datum m b 1) = G.euler (datum m 1 b) := by
    rw [← G.euler_comparison, ← G.euler_comparison]
    exact KroneckerExchangeEuler.euler_eq m b 1 _ _
  rw [bipartite_grassmann m 1 b one_pos hb (Or.inl rfl),he,
    KingWalterExperiment.euler_one_b, Nat.choose_one_right]

end TorusLocalization
