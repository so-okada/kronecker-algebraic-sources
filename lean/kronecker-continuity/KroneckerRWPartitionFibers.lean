import KroneckerRWStableSheets
import KroneckerRWInput

/-! Projecting a graded dimension vector to the ungraded vertices determines
the two ordered partitions uniquely, including every zero entry. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerCanonicalKroneckerModuli KroneckerFiniteEnumerationSourceSplit
attribute [local instance] Classical.decEq Classical.propDecidable

variable {m a b : ℕ}

def parts (x : Fin m → ℕ) (h : ∑ j, x j = a) : OrderedPartition m a :=
  ⟨fun i => ⟨x i, Nat.lt_succ_of_le ((Finset.single_le_sum
    (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq h)⟩, h⟩

def dims (P : OrderedPartition m a) (Q : OrderedPartition m b) : Vertex m → ℕ :=
  Sum.elim (fun i => (P.val i).val) (fun j => (Q.val j).val)

theorem totals (x : Vertex m →₀ ℕ) :
    (∀ v, x.mapDomain side v = dimension b a v) ↔
    (∑ i, x (.inl i)) = a ∧ (∑ j, x (.inr j)) = b := by
  have ht (v : Fin 2) : x.mapDomain side v =
      ∑ u, if side u = v then x u else 0 := by
    rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by intro u; simp)]
    simp only [Finsupp.single_apply, eq_comm]
  simp only [ht]
  constructor
  · intro h
    constructor
    · simpa [dimension, Fintype.sum_sum_type, side] using h 1
    · simpa [dimension, Fintype.sum_sum_type, side] using h 0
  · rintro ⟨ha,hb⟩ v
    fin_cases v <;> simp [dimension, Fintype.sum_sum_type, side, ha, hb]

theorem partitions_unique (x : Vertex m →₀ ℕ) (P P' : OrderedPartition m a)
    (Q Q' : OrderedPartition m b) (h : ∀ v, x v = dims P Q v)
    (h' : ∀ v, x v = dims P' Q' v) : P = P' ∧ Q = Q' := by
  exact ⟨Subtype.ext (funext fun i => Fin.ext ((h (.inl i)).symm.trans (h' (.inl i)))),
    Subtype.ext (funext fun j => Fin.ext ((h (.inr j)).symm.trans (h' (.inr j))))⟩

theorem partitions_exist (x : Vertex m →₀ ℕ)
    (h : ∀ v, x.mapDomain side v = dimension b a v) :
    ∃ (P : OrderedPartition m a) (Q : OrderedPartition m b), ∀ v, x v = dims P Q v := by
  obtain ⟨hp,hq⟩ := (totals x).mp h
  refine ⟨parts _ hp, parts _ hq, ?_⟩
  intro v
  cases v <;> rfl

theorem totals_of_parts (x : Vertex m →₀ ℕ) (P : OrderedPartition m a)
    (Q : OrderedPartition m b) (h : ∀ v, x v = dims P Q v) :
    ∀ v, x.mapDomain side v = dimension b a v := by
  apply (totals x).mpr
  simp only [h]
  exact ⟨P.property,Q.property⟩

variable [NeZero m]

abbrev Fiber (P : OrderedPartition m a) (Q : OrderedPartition m b) :=
  Index (bi m) diff (character b a ∘ side) (dims P Q)

abbrev PartitionIndex (m a b : ℕ) [NeZero m] :=
  Σ P : OrderedPartition m a, Σ Q : OrderedPartition m b, Fiber P Q

def combine (p : PartitionIndex m a b) : AllSheets m (character b a) (dimension b a) :=
  ⟨p.2.2.val, p.2.2.property.1, by
    rw [Finsupp.mapDomain_comp]
    exact totals_of_parts _ p.1 p.2.1 p.2.2.property.2.1, p.2.2.property.2.2⟩

theorem combine_bijective : Function.Bijective (combine (m := m) (a := a) (b := b)) := by
  constructor
  · rintro ⟨P,Q,i⟩ ⟨P',Q',j⟩ h
    have he : i.val = j.val := congrArg Subtype.val h
    have hj := j.property.2.1
    rw [← he] at hj
    obtain ⟨rfl,rfl⟩ := partitions_unique _ P P' Q Q' i.property.2.1 hj
    have hij : i = j := Subtype.ext he
    subst j
    rfl
  · intro i
    have hi := i.property.2.1
    rw [Finsupp.mapDomain_comp] at hi
    obtain ⟨P,Q,h⟩ := partitions_exist _ hi
    exact ⟨⟨P,Q,⟨i.val,i.property.1,h,i.property.2.2⟩⟩, rfl⟩

def partitionEquiv (m a b : ℕ) [NeZero m] :
    PartitionIndex m a b ≃ AllSheets m (character b a) (dimension b a) :=
  Equiv.ofBijective combine combine_bijective

end TorusLocalization
