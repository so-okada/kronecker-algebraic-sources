import KroneckerRWPartitionFibers
import KroneckerRWFiniteGrades

/-! The arithmetic factor in RW Theorem 12.1 for ordinary singular Euler
characteristics. WeightedLocalization is an explicit hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerAbelianCover KroneckerPublishedModuli
open KroneckerCanonicalKroneckerModuli KroneckerFiniteEnumerationSourceSplit
attribute [local instance] Classical.decEq Classical.propDecidable

def base (Q : TypedQuiver) [Fintype Q.V] [Fintype Q.A] (θ : Q.V → ℤ) (δ : Q.V → ℕ) :
    Datum :=
  ⟨Q.V, Q.A, inferInstance, inferInstance, Q.source, Q.target, δ, θ⟩

def gradedSum (Q : TypedQuiver) [Fintype Q.V] [Fintype Q.A]
    (w : Q.A → ℤ) (θ : Q.V → ℤ) (δ : Q.V → ℕ) : ℤ :=
  ∑ i : Index Q w θ δ, term Q w θ i

/-- The geometric theorem needed for the reduction. The sum has one term
per normalized dimension vector with nonempty stable moduli. -/
def WeightedLocalization : Prop :=
  ∀ (Q : TypedQuiver) [Fintype Q.V] [Fintype Q.A]
    (w : Q.A → ℤ) (θ : Q.V → ℤ) (δ : Q.V → ℕ),
    Acyclic (base Q θ δ) → Balanced (base Q θ δ) → Nonzero (base Q θ δ) →
    chi (base Q θ δ) = gradedSum Q w θ δ

variable {m a b : ℕ} [NeZero m]

def bipartiteGradedSum (m a b : ℕ) [NeZero m] : ℤ :=
  ∑ P : OrderedPartition m a, ∑ Q : OrderedPartition m b,
    gradedSum (bi m) diff (character b a ∘ side) (dims P Q)

def partitionTerm (p : PartitionIndex m a b) : ℤ :=
  term (bi m) diff (character b a ∘ side) p.2.2

theorem sum_partitions (m a b : ℕ) [NeZero m] :
    bipartiteGradedSum m a b = ∑ p : PartitionIndex m a b, partitionTerm p := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P _
  rw [Fintype.sum_sigma]
  rfl

def liftEquiv (m a b : ℕ) [NeZero m] :
    Fin m × Index (kr m) color (character b a) (dimension b a) ≃ PartitionIndex m a b :=
  (sheetEquiv m (character b a) (dimension b a)).trans (partitionEquiv m a b).symm

theorem lift_term (p : Fin m × Index (kr m) color (character b a) (dimension b a)) :
    partitionTerm (liftEquiv m a b p) = term (kr m) color (character b a) p.2 := by
  have he : (liftEquiv m a b p).2.2.val = p.2.val.mapDomain (liftV p.1) :=
    congrArg Subtype.val ((partitionEquiv m a b).apply_symm_apply
      (sheetEquiv m (character b a) (dimension b a) p))
  unfold partitionTerm term
  rw [he]
  exact sheet_chi _ _ _

/-- Unconditional comparison of finite sums of actual stable-quotient
Euler characteristics on the two integer covers. -/
theorem graded_rw (m a b : ℕ) [NeZero m] :
    bipartiteGradedSum m a b =
      (m : ℤ) * gradedSum (kr m) color (character b a) (dimension b a) := by
  rw [sum_partitions, ← Equiv.sum_comp (liftEquiv m a b) partitionTerm]
  simp only [lift_term, Fintype.sum_prod_type]
  simp [gradedSum]

omit [NeZero m] in
theorem bi_base (P : OrderedPartition m a) (Q : OrderedPartition m b) :
    base (bi m) (character b a ∘ side) (dims P Q) = bipartiteDatum P Q := by
  have h : character b a ∘ (side (m := m)) =
      Sum.elim (fun _ => -(b : ℤ)) (fun _ => (a : ℤ)) := by
    funext u
    cases u <;> rfl
  rw [h]
  rfl

omit [NeZero m] in
theorem bi_nonzero (P : OrderedPartition m a) (Q : OrderedPartition m b) (ha : 0 < a) :
    Nonzero (bipartiteDatum P Q) := by
  intro hz
  have hp (i : Fin m) : (P.val i).val = 0 := congrFun hz (Sum.inl i)
  have h := P.property
  simp only [hp, Finset.sum_const_zero] at h
  omega

omit [NeZero m] in
theorem bi_localized (L : WeightedLocalization) (P : OrderedPartition m a)
    (Q : OrderedPartition m b) (ha : 0 < a) :
    bipartiteEuler P Q = gradedSum (bi m) diff (character b a ∘ side) (dims P Q) := by
  have h := L (bi m) diff (character b a ∘ side) (dims P Q)
  rw [bi_base] at h
  exact h (bipartite_acyclic P Q) (bipartite_balanced P Q) (bi_nonzero P Q ha)

theorem rw_all_dimensions (L : WeightedLocalization) (G : KroneckerScopedModuli.Geometry)
    (m a b : ℕ) [NeZero m] (ha : 0 < a) (hb : 0 < b) :
    bipartiteSum m a b = (m : ℤ) * G.euler (KroneckerAllMPublishedDatum.datum m b a) := by
  have hk := L (kr m) color (character b a) (dimension b a)
    (KroneckerAllMPublishedDatum.acyclic m b a)
    (KroneckerAllMPublishedDatum.balanced m b a)
    (KroneckerAllMPublishedDatum.nonzero_of_source m b a hb)
  have he : G.euler (KroneckerAllMPublishedDatum.datum m b a) =
      gradedSum (kr m) color (character b a) (dimension b a) :=
    (G.euler_comparison _).symm.trans hk
  rw [he, ← graded_rw]
  unfold bipartiteSum bipartiteGradedSum
  exact Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl
    (fun Q _ => bi_localized L P Q ha))

/-- The production proposition, for all positive k, conditional on the
geometric localization theorem for integral weights. -/
theorem rw_of_weighted_localization (L : WeightedLocalization)
    (G : KroneckerScopedModuli.Geometry) : RWTheorem121 G := by
  intro m a b k hm ha hb _ hk
  let : NeZero m := ⟨by omega⟩
  exact rw_all_dimensions L G m (k * a) (k * b) (Nat.mul_pos hk ha) (Nat.mul_pos hk hb)

end TorusLocalization
