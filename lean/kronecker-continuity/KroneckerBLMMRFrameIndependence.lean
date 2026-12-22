import KroneckerBLMMRTransport

/-! BLMMR Theorem 4.10(2), negative determinant. For the partition bijection see also Burcroff, Lee and Mou, Theorem 5.17 and (5.35), arXiv:2503.03719. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace BLMMR410
open KroneckerStack KroneckerCompatibility KroneckerDyck KroneckerTight
open KroneckerSourceIntervalCounts KroneckerSourceHorizontalShadow
open KroneckerSourceNaturalGradings KroneckerSourceGradingDictionary
open KroneckerDirectShadowBudget KroneckerSourcePeriodicSums
open KroneckerSourcePartitions KroneckerSourcePartitionSums
variable {r : Ray}

def tally (k : ℕ) (z : ℤ) : ℤ := if k ≠ 0 ∧ (k : ℤ) = z then 1 else 0

private theorem count_map {α : Type} (f : α → ℕ) (k : ℕ) (hk : k ≠ 0)
    (l : Multiset α) :
    ((l.map f).count k : ℤ) = (l.map fun i => tally k (f i)).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.count_cons,Multiset.map_cons,Multiset.sum_cons,
        Nat.cast_add,ih]
    by_cases h : k = f x
    · have hx : f x ≠ 0 := h ▸ hk
      simp [tally,h,hx,add_comm]
    · simp [tally,h,hk]

private theorem count_parts {N d : ℕ} (f : Fin N → ℕ)
    (hf : (Finset.univ.val.map f).sum = d) (k : ℕ) :
    (((Nat.Partition.ofSums d _ hf).parts.count k) : ℤ) =
      ∑ i : Fin N, tally k (f i) := by
  by_cases hk : k = 0
  · subst k
    rw [Nat.Partition.count_ofSums_zero]
    simp [tally]
  rw [Nat.Partition.count_ofSums_of_ne_zero hf hk]
  exact count_map f k hk Finset.univ.val

namespace Frame
variable (D B : Frame r)

theorem count_horizontal {g : Fin D.n → ℕ} (h : NaturalTight D.shape r.a r.b g) (k : ℕ) :
    ((horizontalPartition h).parts.count k : ℤ) =
      ∑ i ∈ Finset.Ico 0 D.n, tally k (hGrade (D.edges g i)) := by
  refine (count_parts (hTerm D.shape g) (horizontal_total_of_tight h) k).trans ?_
  rw [Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  unfold edges
  rw [natural_trace_before]
  cases he : D.shape i.val <;> simp [hTerm,hGrade,he]

theorem count_vertical {g : Fin D.n → ℕ} (h : NaturalTight D.shape r.a r.b g) (k : ℕ) :
    ((verticalPartition h).parts.count k : ℤ) =
      ∑ i ∈ Finset.Ico 0 D.n, tally k (vGrade (D.edges g i)) := by
  refine (count_parts (vTerm D.shape g) (vertical_total_of_tight h) k).trans ?_
  rw [Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  unfold edges
  rw [natural_trace_before]
  cases he : D.shape i.val <;> simp [vTerm,vGrade,he]

theorem copy_signature {g : Fin D.n → ℕ} {s : Fin r.g} (hl : D.Located g s)
    (ht : NaturalTight D.shape r.a r.b g) :
    signature (D.copy_tight B hl ht) = signature ht := by
  apply Prod.ext
  · change verticalPartition (D.copy_tight B hl ht) = verticalPartition ht
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro k
    apply Int.ofNat_inj.mp
    rw [B.count_vertical,D.count_vertical]
    apply D.copy_sum B hl (fun e => tally k (vGrade e))
    intro e he
    rw [((KroneckerSourceDominantShadow.zero_grade_iff e).mp he).2]
    simp [tally]
  · change horizontalPartition (D.copy_tight B hl ht) = horizontalPartition ht
    apply Nat.Partition.ext
    apply Multiset.ext.mpr
    intro k
    apply Int.ofNat_inj.mp
    rw [B.count_horizontal,D.count_horizontal]
    apply D.copy_sum B hl (fun e => tally k (hGrade e))
    intro e he
    rw [((KroneckerSourceDominantShadow.zero_grade_iff e).mp he).1]
    simp [tally]

abbrev Fiber (P : Nat.Partition r.a × Nat.Partition r.b) :=
  {g : Grading D.n r.a r.b D.shape // sig g = P}

variable {P : Nat.Partition r.a × Nat.Partition r.b}

def phase (g : D.Fiber P) : Fin r.g := Classical.choose (D.locate g.val.property)

theorem phase_spec (g : D.Fiber P) : D.Located g.val.val (D.phase g) :=
  Classical.choose_spec (D.locate g.val.property)

def send (g : D.Fiber P) : B.Fiber P :=
  ⟨⟨D.copy B g.val.val (D.phase g),D.copy_tight B (D.phase_spec g) g.val.property⟩,
    (D.copy_signature B (D.phase_spec g) g.val.property).trans g.property⟩

theorem send_back (g : D.Fiber P) : B.send D (D.send B g) = g := by
  have he : B.phase (D.send B g) = D.phase g :=
    B.unique (B.phase_spec (D.send B g)) (D.copy_located B (D.phase_spec g))
  apply Subtype.ext
  apply Subtype.ext
  change B.copy D (D.copy B g.val.val (D.phase g)) (B.phase (D.send B g)) = g.val.val
  rw [he]
  exact D.copy_back B (D.phase_spec g)

def fiberEquiv (P : Nat.Partition r.a × Nat.Partition r.b) : D.Fiber P ≃ B.Fiber P where
  toFun := D.send B
  invFun := B.send D
  left_inv := D.send_back B
  right_inv := B.send_back D

theorem frame_independence (P : Nat.Partition r.a × Nat.Partition r.b) :
    coefficient D.n r.a r.b D.shape P = coefficient B.n r.a r.b B.shape P :=
  Nat.card_congr (D.fiberEquiv B P)
end Frame

open KroneckerSourceMaximalPath
def ray (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : Ray where
  a := a
  b := b
  g := Nat.gcd a b
  L := ((a+b) / Nat.gcd a b : ℕ)
  q := (b / Nat.gcd a b : ℕ)
  ha := ha
  hb := hb
  hg := Nat.gcd_pos_of_pos_left b ha
  period := by
    exact_mod_cast Nat.div_mul_cancel (dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  height := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right a b)

def lambda (a b : ℕ) (P : Nat.Partition a × Nat.Partition b) : ℕ := by
  classical
  exact if h : 0 < a ∧ 0 < b then
    if f : Nonempty (Frame (ray a b h.1 h.2)) then
      let D := Classical.choice f
      coefficient D.n a b D.shape P
    else 0
  else 0

theorem count (a b d₁ d₂ : ℕ) (shape : ℕ → Bool) (ha : 0 < a) (hb : 0 < b)
    (hx : a ≤ d₁) (hy : b ≤ d₂) (hm : Maximal d₁ d₂ shape)
    (hd : (a : ℤ) * d₂ - (b : ℤ) * d₁ = -(Nat.gcd a b : ℕ))
    (P : Nat.Partition a × Nat.Partition b) :
    lambda a b P = coefficient (d₁+d₂) a b shape P := by
  let D : Frame (ray a b ha hb) :=
    ⟨d₁,d₂,shape,hx,hy,by
      change (d₁ : ℤ) * b - (d₂ : ℤ) * a = Nat.gcd a b
      linarith, hm⟩
  have h : Nonempty (Frame (ray a b ha hb)) := ⟨D⟩
  unfold lambda
  rw [dite_eq_left (And.intro ha hb),dite_eq_left h]
  exact (Classical.choice h).frame_independence D P

end BLMMR410
