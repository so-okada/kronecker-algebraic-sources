import KroneckerCitedGeometry

/-! Shared definitions for localization and the bipartite Euler sum.
The localization proof imports these definitions independently of BLMMR. -/
noncomputable section
set_option autoImplicit false
namespace KroneckerFiniteEnumerationSourceSplit
open KroneckerScopedModuli KroneckerOrdinarySingularEuler
open scoped BigOperators
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Ordered length-m partitions, including zero entries as in RW Section 3.
They are different types from the unordered partitions in BLMMR. -/
abbrev OrderedPartition (m n : ℕ) :=
  {p : Fin m → Fin (n + 1) // ∑ i, (p i).val = n}

/-- RW's complete bipartite quiver K(m,m): arrows go from the second
ordered partition to the first. The weight is negative on proper subobjects. -/
def bipartiteDatum {m a b : ℕ} (P : OrderedPartition m a) (Q : OrderedPartition m b) : Datum where
  V := Fin m ⊕ Fin m
  A := Fin m × Fin m
  vertices := inferInstance
  arrows := inferInstance
  source e := Sum.inr e.2
  target e := Sum.inl e.1
  dimension := Sum.elim (fun i => (P.val i).val) (fun j => (Q.val j).val)
  weight := Sum.elim (fun _ => -(b : ℤ)) (fun _ => (a : ℤ))

theorem bipartite_acyclic {m a b : ℕ}
    (P : OrderedPartition m a) (Q : OrderedPartition m b) : Acyclic (bipartiteDatum P Q) := by
  refine ⟨Sum.elim (fun _ => 1) (fun _ => 0), ?_⟩
  intro e
  change (0 : ℕ) < 1
  decide

theorem bipartite_balanced {m a b : ℕ}
    (P : OrderedPartition m a) (Q : OrderedPartition m b) : Balanced (bipartiteDatum P Q) := by
  have hp : (∑ i, ((P.val i).val : ℤ)) = a := by exact_mod_cast P.property
  have hq : (∑ j, ((Q.val j).val : ℤ)) = b := by exact_mod_cast Q.property
  change (∑ v : Fin m ⊕ Fin m,
    (Sum.elim (fun _ => -(b : ℤ)) (fun _ => (a : ℤ)) v) *
      ((Sum.elim (fun i => (P.val i).val) (fun j => (Q.val j).val) v : ℕ) : ℤ)) = 0
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
  rw [hp, hq]
  ring

/-- Actual ordinary singular Euler characteristic of the stable quotient.
Finite homology follows from the stable quotient realization theorem. -/
def bipartiteEuler {m a b : ℕ} (P : OrderedPartition m a) (Q : OrderedPartition m b) : ℤ :=
  ordinaryEuler (canonical (bipartiteDatum P Q))
    (Classical.choice (KroneckerCitedGeometry.king_dimca_realization (bipartiteDatum P Q)
      (bipartite_acyclic P Q) (bipartite_balanced P Q))).canonicalAdmissible

def bipartiteSum (m a b : ℕ) : ℤ :=
  ∑ P : OrderedPartition m a, ∑ Q : OrderedPartition m b, bipartiteEuler P Q

/-- Reineke–Weist Theorem 12.1, with stability as in §4 and the balanced
case of Theorem 15.2. The pair (ka,kb) has sink dimension ka and source
dimension kb. The theorem holds for all k > 0. The bipartite comparison
`blmmr_first_coefficient` specializes it to k = 1. -/
def RWTheorem121 (G : Geometry) : Prop :=
  ∀ m a b k, 3 ≤ m → 0 < a → 0 < b → a.Coprime b → 0 < k →
    bipartiteSum m (k * a) (k * b) =
      (m : ℤ) * G.euler (KroneckerAllMPublishedDatum.datum m (k * b) (k * a))

end KroneckerFiniteEnumerationSourceSplit
