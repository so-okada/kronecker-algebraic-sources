import KroneckerBLMMRFlagAction
import KroneckerBLMMRFlagWeights
import KroneckerBLMMRFlagUniqueness
import KroneckerBLMMRCut

/-!
# From the two arrays to labelled vectors

The axis lists are in *product* order. The list of sinks describes the
inverse product, so its labels are decreasing. The sources are increasing.
No assumption on the Euler characteristic occurs in this file.
-/
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Recurrence
open scoped BigOperators

def part (t : Bool) (R : Finset Label) : Finset Label :=
  R.filter (fun i => i.1 = t)

def size (t : Bool) (R : Finset Label) : ℕ := (part t R).card

def singles (l : List Label) : List (Finset Label) := l.map (fun i => {i})

structure Arm (t : Bool) (L : Finset Label) (l : List Label) : Prop where
  nodup : l.Nodup
  order : l.Pairwise (precedes t)
  labels : ∀ i, i ∈ l ↔ i ∈ L ∧ i.1 = t

theorem size_mono {R L : Finset Label} (t : Bool) (h : R ⊆ L) :
    size t R ≤ size t L := by
  unfold size part
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩

theorem label_degree (m r s : ℕ) (R : Finset Label) :
    (kronecker m r s).degree R = delta r s (size false R) (size true R) := by
  have hr : (∑ i ∈ R, if i.1 = true then (r : ℤ) else 0) =
      (r : ℤ) * size true R := by
    rw [← Finset.sum_filter]
    simp [size, part, mul_comm]
  have hs : (∑ i ∈ R, if i.1 = false then (s : ℤ) else 0) =
      (s : ℤ) * size false R := by
    rw [← Finset.sum_filter]
    simp [size, part, mul_comm]
  unfold delta
  rw [← hr, ← hs, ← Finset.sum_sub_distrib]
  unfold Form.degree
  apply Finset.sum_congr rfl
  intro i _
  cases hi : i.1 <;> simp [kronecker, hi]

theorem parts_union (t : Bool) (R : Finset Label) : part (!t) R ∪ part t R = R := by
  ext i
  cases t <;> cases hi : i.1 <;> simp [part, hi]

theorem size_nonzero {R : Finset Label} (h : R ≠ ∅) : size false R + size true R ≠ 0 := by
  intro hz
  have hp : part false R = ∅ := Finset.card_eq_zero.mp
    (show size false R = 0 by omega)
  have hq : part true R = ∅ := Finset.card_eq_zero.mp
    (show size true R = 0 by omega)
  have he : part false R ∪ part true R = R := parts_union true R
  rw [hp, hq, Finset.empty_union] at he
  exact h he.symm

private theorem split_parts (t : Bool) (R A : Finset Label) (ha : A ⊆ part t R) :
    size t (part (!t) R ∪ A) = A.card ∧
    size (!t) (part (!t) R ∪ A) = size (!t) R := by
  have h (i : Label) (hi : i ∈ A) : i.1 = t := (Finset.mem_filter.mp (ha hi)).2
  have opposite (i : Label) (hi : i.1 = (!t)) : i.1 ≠ t := by
    rw [hi]
    cases t <;> decide
  unfold size
  constructor
  · apply congrArg Finset.card
    ext i
    simp only [part, Finset.mem_filter, Finset.mem_union]
    have hA := h i
    have hF := opposite i
    tauto
  · apply congrArg Finset.card
    ext i
    simp only [part, Finset.mem_filter, Finset.mem_union]
    have hA := h i
    have hF := opposite i
    tauto

/-- A uniform version of the two singleton actions in Lemma 6.
The function f takes the active arm size first and the other size second. -/
theorem arm_action {t : Bool} {L R : Finset Label} {l : List Label}
    (m r s : ℕ) (arm : Arm t L l) (hr : R ⊆ L)
    (hc : size (!t) R ≤ limit t r s)
    (v : Vec Label) (f : ℕ → ℕ → ℤ)
    (hv : ∀ S, v S = ((size t S).factorial : ℤ) * f (size t S) (size (!t) S)) :
    (kronecker m r s).product (fun _ => sign t) (singles l) v R =
      radial (m * (limit t r s - size (!t) R)) (size t R)
        (fun k => f k (size (!t) R)) := by
  let w := l.filter (fun i => decide (i ∈ R))
  have hw : w.toFinset = part t R := by
    ext i
    simp only [w, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      arm.labels, part, Finset.mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hr h.1, h.2⟩, h.1⟩⟩
  have hn : w.Nodup := arm.nodup.filter (fun i => decide (i ∈ R))
  have hs : w.Pairwise (precedes t) := arm.order.filter (fun i => decide (i ∈ R))
  have hl : ∀ i ∈ w, i.1 = t := by
    intro i hi
    exact ((arm.labels i).mp (List.mem_filter.mp hi).1).2
  have hf : ∀ i ∈ part (!t) R, i.1 ≠ t := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [hi']
    cases t <;> decide
  have hd : Disjoint (part (!t) R) w.toFinset := by
    rw [hw]
    exact Finset.disjoint_left.mpr (fun i hi hj => hf i hi (Finset.mem_filter.mp hj).2)
  have hlen : w.length = size t R := by
    unfold size
    rw [← List.toFinset_card_of_nodup hn, hw]
  have hu : part (!t) R ∪ w.toFinset = R := by rw [hw, parts_union]
  have fact := (kronecker m r s).product_singletons_radial w (sign t) (part (!t) R)
    (m * (limit t r s - size (!t) R)) v (fun k => f k (size (!t) R)) hn hd
    (label_weight m r s t w (part (!t) R) hc hf hl hs) (by
      intro A ha
      rw [hw] at ha
      obtain ⟨h₁, h₂⟩ := split_parts t R A ha
      rw [hv, h₁, h₂])
  rw [hu, hlen] at fact
  unfold singles
  rw [(kronecker m r s).product_singletons_filter l (sign t) v R]
  exact fact

def liftArray (f : ℕ → ℕ → ℤ) : Vec Label := fun R =>
  ((size false R).factorial : ℤ) * ((size true R).factorial : ℤ) *
    f (size false R) (size true R)

private theorem scale_radial (c h : ℕ) (z : ℤ) (f : ℕ → ℤ) :
    radial c h (fun k => z * f k) =
      (h.factorial : ℤ) * z * (f h +
        ∑ i ∈ Finset.range h, (c.choose (i+1) : ℤ) * f (h-(i+1))) := by
  unfold radial
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  have tail : (∑ i ∈ Finset.range h, (c.choose (i+1) : ℤ) * (z * f (h-(i+1)))) =
      z * ∑ i ∈ Finset.range h, (c.choose (i+1) : ℤ) * f (h-(i+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [tail]
  ring

/-- The array recurrence gives the labelled equation on every subcollection. -/
theorem lift_balanced {m a b r s : ℕ} {L : Finset Label} {l k : List Label}
    (ha : size false L = a) (hb : size true L = b) (hr : a ≤ r) (hs : b ≤ s)
    (hl : Arm false L l) (hk : Arm true L k) {U : Table ℤ}
    (hU : Solution a b r s (binLeft m s) (binRight m r) U) :
    (kronecker m r s).BalancedPair L (singles l) (singles k)
      (fun _ => -1) (fun _ => 1)
      (liftArray (fun p q => (U p q).1)) (liftArray (fun p q => (U p q).2)) := by
  have bound (R : Finset Label) (hR : R ⊆ L) : size false R ≤ a ∧ size true R ≤ b :=
    ⟨(size_mono false hR).trans ha.le, (size_mono true hR).trans hb.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [liftArray, size, part, hU.origin]
  · intro R hR hn hd
    rw [label_degree] at hd
    obtain ⟨hp,hq⟩ := bound R hR
    simp only [liftArray, hU.plus _ _ hp hq (size_nonzero hn) hd, mul_zero]
  · intro R hR hn hd
    rw [label_degree] at hd
    obtain ⟨hp,hq⟩ := bound R hR
    simp only [liftArray, hU.minus _ _ hp hq (size_nonzero hn) hd, mul_zero]
  · intro R hR
    obtain ⟨hp,hq⟩ := bound R hR
    have hleft : (kronecker m r s).product (fun _ => -1) (singles l)
        (liftArray (fun p q => (U p q).1)) R =
          radial (m * (s - size true R)) (size false R)
            (fun p => ((size true R).factorial : ℤ) * (U p (size true R)).1) :=
      arm_action m r s hl hR (hq.trans hs)
        (liftArray (fun p q => (U p q).1))
        (fun p q => (q.factorial : ℤ) * (U p q).1)
        (by intro S; simp only [liftArray, Bool.not_false, mul_assoc])
    have hright : (kronecker m r s).product (fun _ => 1) (singles k)
        (liftArray (fun p q => (U p q).2)) R =
          radial (m * (r - size false R)) (size true R)
            (fun q => ((size false R).factorial : ℤ) * (U (size false R) q).2) :=
      arm_action m r s hk hR (hp.trans hr)
        (liftArray (fun p q => (U p q).2))
        (fun q p => (p.factorial : ℤ) * (U p q).2)
        (by intro S; simp only [liftArray, Bool.not_true]; ring)
    rw [hleft, hright, scale_radial _ _ _ (fun p => (U p (size true R)).1),
      scale_radial _ _ _ (fun q => (U (size false R) q).2)]
    have he := hU.balance _ _ hp hq
    unfold leftTail rightTail binLeft binRight at he
    rw [he, mul_comm ((size false R).factorial : ℤ) ((size true R).factorial : ℤ)]

end BLMMRPrimitive.Flags
