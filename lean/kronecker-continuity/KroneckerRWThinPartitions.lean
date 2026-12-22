import KroneckerRWOutsideRoots
import KingWalterGrassmannEuler

/-! Thin ordered partitions and the Grassmannian on the Kronecker side.
This imports the King–Walter proof. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace TorusLocalization
open KroneckerFiniteEnumerationSourceSplit
attribute [local instance] Classical.decEq Classical.propDecidable

variable {m a : ℕ}

def Thin (P : OrderedPartition m a) : Prop := ∀ i, (P.val i).val ≤ 1

theorem square_ge (P : OrderedPartition m a) : a ≤ squareSum P := by
  exact P.property.ge.trans (Finset.sum_le_sum fun i _ => Nat.le_mul_self _)

theorem square_eq (P : OrderedPartition m a) (h : squareSum P = a) : Thin P := by
  intro i
  have he : ∀ j ∈ (Finset.univ : Finset (Fin m)), (P.val j).val =
      (P.val j).val * (P.val j).val :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ => Nat.le_mul_self (P.val j).val)).mp
      (P.property.trans h.symm)
  have hx := he i (Finset.mem_univ i)
  by_contra! hn
  nlinarith

theorem one_thin (P : OrderedPartition m 1) : Thin P := fun i =>
  Nat.le_of_lt_succ (P.val i).isLt

def supportOf (P : OrderedPartition m a) : Finset (Fin m) :=
  Finset.univ.filter (fun i => (P.val i).val = 1)

theorem support_iff (P : OrderedPartition m a) (i : Fin m) :
    i ∈ supportOf P ↔ (P.val i).val = 1 := by simp [supportOf]

theorem support_card (P : OrderedPartition m a) (h : Thin P) : (supportOf P).card = a := by
  have he (i : Fin m) : (P.val i).val = if (P.val i).val = 1 then 1 else 0 := by
    have := h i
    split <;> omega
  refine Eq.trans ?_ P.property
  rw [Finset.sum_congr rfl (fun i _ => he i)]
  simp [supportOf]

def toSubset (p : {P : OrderedPartition m a // Thin P}) : Set.powersetCard (Fin m) a :=
  ⟨supportOf p.val, support_card p.val p.property⟩

theorem toSubset_bijective : Function.Bijective (@toSubset m a) := by
  constructor
  · intro p q h
    have hs : supportOf p.val = supportOf q.val := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Fin.ext
    have h₁ := p.property i
    have h₂ := q.property i
    have he : (p.val.val i).val = 1 ↔ (q.val.val i).val = 1 := by
      rw [← support_iff, ← support_iff, hs]
    omega
  · intro s
    have hs : s.val.card = a := s.property
    let u (i : Fin m) := if i ∈ s.val then 1 else (0 : ℕ)
    have hu : ∑ i, u i = a := by
      simp [u,hs]
    let P : OrderedPartition m a := ⟨fun i => ⟨u i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hu)⟩,hu⟩
    have hp : Thin P := fun i => by change u i ≤ 1; unfold u; split <;> decide
    refine ⟨⟨P,hp⟩,Subtype.ext ?_⟩
    change supportOf P = s.val
    ext i
    rw [support_iff]
    change u i = 1 ↔ _
    simp [u]

theorem thin_card (m a : ℕ) :
    Nat.card {P : OrderedPartition m a // Thin P} = m.choose a := by
  rw [Nat.card_congr (Equiv.ofBijective toSubset toSubset_bijective),
    Set.powersetCard.card,Nat.card_eq_fintype_card,Fintype.card_fin]

end TorusLocalization
