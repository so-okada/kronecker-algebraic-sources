import Mathlib

/-!
# Finite labelled operators

This file proves the algebraic wall identity and determinant-one extraction
in the flag proof notes linked from ../BLMMR-PRIMITIVE.md. Vectors are functions of the *output* subset. All maps are
defined by their coordinates. The coefficients at a crossing are arbitrary
integers. Their geometric interpretation is a separate problem.
-/

set_option autoImplicit false

namespace BLMMRPrimitive.Flags

abbrev Vec (α : Type*) := Finset α → ℤ

/-- A single label contributes a degree and a row of an integer matrix. -/
structure Form (α : Type*) where
  m : ℤ
  weight : α → ℤ
  entry : α → α → ℤ

/-- Labels (false,i) are sinks, (true,i) are sources. The entries sum to
the flag-quiver Euler form in Equation (6). -/
def kronecker (m r s : ℕ) : Form (Bool × ℕ) where
  m := m
  weight := fun i => if i.1 = true then (r : ℤ) else -(s : ℤ)
  entry := fun i j =>
    if i.1 = j.1 then (if j.2 ≤ i.2 then 1 else 0)
    else if i.1 = true then -(m : ℤ) else 0

namespace Form

variable {α : Type*} (D : Form α)

def degree (S : Finset α) : ℤ := ∑ i ∈ S, D.weight i

def B (S T : Finset α) : ℤ := ∑ i ∈ S, ∑ j ∈ T, D.entry i j

def skew (S T : Finset α) : ℤ := D.B S T - D.B T S

def z (S R : Finset α) : ℤ := D.m * D.degree S + D.skew S R

theorem skew_swap (S T : Finset α) : D.skew T S = -D.skew S T := by
  unfold skew
  ring

theorem z_self (S : Finset α) : D.z S S = D.m * D.degree S := by
  simp [z, skew]

variable [DecidableEq α] {S T R : Finset α}

theorem degree_union (h : Disjoint S T) :
    D.degree (S ∪ T) = D.degree S + D.degree T := by
  unfold degree
  rw [Finset.sum_union h]

theorem skew_union (h : Disjoint S T) (R : Finset α) :
    D.skew (S ∪ T) R = D.skew S R + D.skew T R := by
  simp only [skew, B, Finset.sum_union h, Finset.sum_add_distrib]
  ring

theorem z_union (h : Disjoint S T) (R : Finset α) :
    D.z (S ∪ T) R = D.z S R + D.z T R := by
  simp only [z, D.degree_union h, D.skew_union h]
  ring

private theorem diff_disjoint (R S : Finset α) : Disjoint (R \ S) S := by
  exact Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2

theorem degree_split (h : S ⊆ R) :
    D.degree (R \ S) + D.degree S = D.degree R := by
  rw [← D.degree_union (diff_disjoint R S), Finset.sdiff_union_of_subset h]

theorem z_diff (h : S ⊆ R) (T : Finset α) :
    D.z T (R \ S) = D.z T R - D.skew T S := by
  have hu := D.skew_union (diff_disjoint R S) T
  rw [Finset.sdiff_union_of_subset h, D.skew_swap T R, D.skew_swap T (R \ S),
    D.skew_swap T S] at hu
  unfold z
  omega

/-- Equation (9) on coefficients. If S ⊆ R, the input index is R \ S.
The multiplier z S R equals z S (R \ S) since skew S S = 0. -/
def N (S : Finset α) (v : Vec α) : Vec α := fun R =>
  if S ⊆ R then D.z S R * v (R \ S) else 0

def factor (S : Finset α) (x : ℤ) (v : Vec α) : Vec α := fun R =>
  v R + x * D.N S v R

private theorem sub_diff : T ⊆ R \ S ↔ T ⊆ R ∧ Disjoint S T := by
  constructor
  · intro h
    exact ⟨fun _ hi => (Finset.mem_sdiff.mp (h hi)).1,
      Finset.disjoint_right.mpr fun _ hi => (Finset.mem_sdiff.mp (h hi)).2⟩
  · rintro ⟨h, hd⟩ i hi
    exact Finset.mem_sdiff.mpr ⟨h hi, Finset.disjoint_right.mp hd hi⟩

private theorem diff_diff (R S T : Finset α) :
    (R \ S) \ T = R \ (S ∪ T) := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem overlap (h : ¬Disjoint S T) (v : Vec α) (R : Finset α) :
    D.N S (D.N T v) R = 0 := by
  have hn : ¬ T ⊆ R \ S := fun ht => h (sub_diff.mp ht).2
  simp [N, hn]

theorem square_zero (h : S.Nonempty) (v : Vec α) :
    D.N S (D.N S v) = 0 := by
  obtain ⟨i, hi⟩ := h
  funext R
  have hn : ¬Disjoint S S := fun hd => Finset.disjoint_left.mp hd hi hi
  exact D.overlap hn v R

/-- Equation (10) with the matrix product in the order of the flag proof notes linked from ../BLMMR-PRIMITIVE.md. -/
theorem commutator (h : Disjoint S T) (v : Vec α) (R : Finset α) :
    D.N S (D.N T v) R - D.N T (D.N S v) R =
      D.skew S T * D.N (S ∪ T) v R := by
  have hu : S ∪ T ⊆ R ↔ S ⊆ R ∧ T ⊆ R := by
    constructor
    · intro hsub
      exact ⟨fun _ hi => hsub (Finset.mem_union.mpr (.inl hi)),
        fun _ hi => hsub (Finset.mem_union.mpr (.inr hi))⟩
    · exact fun hsub => Finset.union_subset hsub.1 hsub.2
  by_cases hs : S ⊆ R
  · by_cases ht : T ⊆ R
    · have hts : T ⊆ R \ S := sub_diff.mpr ⟨ht, h⟩
      have hst : S ⊆ R \ T := sub_diff.mpr ⟨hs, h.symm⟩
      have hut := hu.mpr ⟨hs, ht⟩
      simp only [N, ite_eq_left hs, ite_eq_left ht, ite_eq_left hts, ite_eq_left hst, ite_eq_left hut]
      rw [D.z_diff hs T, D.z_diff ht S, D.skew_swap S T, D.z_union h,
        diff_diff R S T, diff_diff R T S, Finset.union_comm T S]
      ring
    · simp [N, sub_diff, hu, hs, ht]
  · simp [N, sub_diff, hu, hs]

theorem N_factor (S T : Finset α) (y : ℤ) (v : Vec α) (R : Finset α) :
    D.N S (D.factor T y v) R = D.N S v R + y * D.N S (D.N T v) R := by
  by_cases hs : S ⊆ R <;> simp only [N, factor, hs, ite_true, ite_false] <;> ring

theorem two_factors (S T : Finset α) (x y : ℤ) (v : Vec α) (R : Finset α) :
    D.factor S x (D.factor T y v) R =
      (v R + y * D.N T v R) + x * (D.N S v R + y * D.N S (D.N T v) R) := by
  change (v R + y * D.N T v R) + x * D.N S (D.factor T y v) R = _
  rw [D.N_factor]

theorem inverse (h : S.Nonempty) (x : ℤ) (v : Vec α) :
    D.factor S (-x) (D.factor S x v) = v := by
  funext R
  rw [D.two_factors, D.square_zero h]
  change (v R + x * D.N S v R) + (-x) * (D.N S v R + x * (0 : ℤ)) = v R
  ring

theorem overlap_commute (h : ¬Disjoint S T) (x y : ℤ) (v : Vec α) :
    D.factor S x (D.factor T y v) = D.factor T y (D.factor S x v) := by
  have ht : ¬Disjoint T S := fun h' => h h'.symm
  funext R
  rw [D.two_factors, D.two_factors, D.overlap h, D.overlap ht]
  ring

/-- S moves left past T. The union coefficient changes from c to
c − skew(S,T)xy. This is the entire local reordering identity. -/
theorem wall (h : Disjoint S T) (hs : S.Nonempty) (ht : T.Nonempty)
    (x y c : ℤ) (v : Vec α) :
    D.factor (S ∪ T) (c - D.skew S T * x * y) (D.factor S x (D.factor T y v)) =
    D.factor (S ∪ T) c (D.factor T y (D.factor S x v)) := by
  have hu : ¬Disjoint (S ∪ T) S := by
    obtain ⟨i, hi⟩ := hs
    exact fun h' => Finset.disjoint_left.mp h' (Finset.mem_union.mpr (.inl hi)) hi
  have hv : ¬Disjoint (S ∪ T) T := by
    obtain ⟨i, hi⟩ := ht
    exact fun h' => Finset.disjoint_left.mp h' (Finset.mem_union.mpr (.inr hi)) hi
  funext R
  have aux (a b : ℤ) (A C : Finset α) (ha : ¬Disjoint (S ∪ T) A)
      (hb : ¬Disjoint (S ∪ T) C) :
      D.N (S ∪ T) (D.factor A a (D.factor C b v)) R = D.N (S ∪ T) v R := by
    rw [D.N_factor, D.overlap ha, D.N_factor, D.overlap hb]
    ring
  have hc := D.commutator h v R
  change D.factor S x (D.factor T y v) R +
      (c - D.skew S T * x * y) * D.N (S ∪ T) (D.factor S x (D.factor T y v)) R =
    D.factor T y (D.factor S x v) R +
      c * D.N (S ∪ T) (D.factor T y (D.factor S x v)) R
  rw [aux x y S T hu hv, aux y x T S hv hu, D.two_factors, D.two_factors]
  linear_combination x * y * hc

/-- Products act from the right, in the written order of (11). -/
def product (x : Vec α) (l : List (Finset α)) (v : Vec α) : Vec α :=
  l.foldr (fun S w => D.factor S (x S) w) v

@[simp] theorem product_nil (x : Vec α) (v : Vec α) :
    D.product x [] v = v := rfl

@[simp] theorem product_cons (x : Vec α) (S : Finset α) (l : List (Finset α)) (v : Vec α) :
    D.product x (S :: l) v = D.factor S (x S) (D.product x l v) := rfl

theorem product_append (x : Vec α) (l k : List (Finset α)) (v : Vec α) :
    D.product x (l ++ k) v = D.product x l (D.product x k v) := by
  induction l with
  | nil => rfl
  | cons S l ih => simp only [List.cons_append, product_cons, ih]

theorem product_inverse (x : Vec α) (l : List (Finset α))
    (hl : ∀ S ∈ l, S.Nonempty) (v : Vec α) :
    D.product (fun S => -x S) l.reverse (D.product x l v) = v := by
  induction l with
  | nil => rfl
  | cons S l ih =>
    have hs := hl S (by simp)
    have hk : ∀ T ∈ l, T.Nonempty := fun T hT => hl T (by simp [hT])
    simp only [List.reverse_cons, product_append, product_cons, product_nil, D.inverse hs]
    exact ih hk

theorem product_inverse_right (x : Vec α) (l : List (Finset α))
    (hl : ∀ S ∈ l, S.Nonempty) (v : Vec α) :
    D.product x l (D.product (fun S => -x S) l.reverse v) = v := by
  have hr : ∀ S ∈ l.reverse, S.Nonempty := by simpa using hl
  simpa using D.product_inverse (fun S => -x S) l.reverse hr v

theorem product_congr {x y : Vec α} {l : List (Finset α)}
    (he : ∀ S ∈ l, x S = y S) (v : Vec α) :
    D.product x l v = D.product y l v := by
  induction l with
  | nil => rfl
  | cons S l ih =>
    have hs := he S (by simp)
    have ht : ∀ T ∈ l, x T = y T := fun T hT => he T (by simp [hT])
    rw [product_cons, product_cons, hs, ih ht]

/-- A finite derivation of reorderings. Each generating rule is local.
Use append with same to keep arbitrary surrounding subwords on which
the coefficients agree. The union is placed first in a wall move, since
overlap permits its interchange with either constituent. -/
inductive Sweep {α : Type*} [DecidableEq α] (D : Form α) :
    Vec α → List (Finset α) → Vec α → List (Finset α) → Prop
  | same {x y : Vec α} {l : List (Finset α)}
      (he : ∀ S ∈ l, x S = y S) : Sweep D x l y l
  | remove {x : Vec α} {S : Finset α}
      (h : x S = 0) : Sweep D x [S] x []
  | swap {x : Vec α} {S T : Finset α}
      (h : ¬Disjoint S T) : Sweep D x [S, T] x [T, S]
  | cross {x y : Vec α} {S T : Finset α}
      (h : Disjoint S T) (hs : S.Nonempty) (ht : T.Nonempty)
      (es : y S = x S) (et : y T = x T)
      (ec : y (S ∪ T) = x (S ∪ T) - D.skew S T * x S * x T) :
      Sweep D x [S ∪ T, T, S] y [S ∪ T, S, T]
  | append {x y : Vec α} {l₁ k₁ l₂ k₂ : List (Finset α)}
      (h₁ : Sweep D x l₁ y k₁) (h₂ : Sweep D x l₂ y k₂) :
      Sweep D x (l₁ ++ l₂) y (k₁ ++ k₂)
  | symm {x y : Vec α} {l k : List (Finset α)}
      (h : Sweep D x l y k) : Sweep D y k x l
  | trans {x y z : Vec α} {l k j : List (Finset α)}
      (h₁ : Sweep D x l y k) (h₂ : Sweep D y k z j) : Sweep D x l z j

theorem Sweep.product_eq {D : Form α} {x y : Vec α} {l k : List (Finset α)}
    (h : Sweep D x l y k) (v : Vec α) :
    D.product x l v = D.product y k v := by
  induction h generalizing v with
  | same he => exact D.product_congr he v
  | remove hz =>
    funext R
    simp [factor, hz]
  | swap hd =>
    simp only [product_cons, product_nil]
    exact D.overlap_commute hd _ _ v
  | cross hd hs ht es et ec =>
    simp only [product_cons, product_nil, es, et, ec]
    exact (D.wall hd hs ht _ _ _ v).symm
  | append _ _ ih₁ ih₂ =>
    rw [D.product_append, D.product_append, ih₁, ih₂]
  | symm _ ih => exact (ih v).symm
  | trans _ _ ih₁ ih₂ => exact (ih₁ v).trans (ih₂ v)

theorem Sweep.context {D : Form α} {x y : Vec α} {l k : List (Finset α)}
    (h : Sweep D x l y k) (p q : List (Finset α))
    (hp : ∀ S ∈ p, x S = y S) (hq : ∀ S ∈ q, x S = y S) :
    Sweep D x ((p ++ l) ++ q) y ((p ++ k) ++ q) :=
  .append (.append (.same hp) h) (.same hq)

def unitVector : Vec α := fun R => if R = ∅ then 1 else 0

theorem product_origin (x : Vec α) (l : List (Finset α)) :
    D.product x l unitVector ∅ = 1 := by
  induction l with
  | nil => simp [unitVector]
  | cons S l ih =>
    by_cases hs : S = ∅
    · subst S
      simp [factor, N, z, degree, skew, ih]
    · have hn : ¬ S ⊆ (∅ : Finset α) := by simpa using hs
      simp [factor, N, hn, ih]

/-- Take ε = 1 for the positive factors and ε = -1 for the negative
factors. Reversing their order or negating coefficients is allowed. -/
theorem product_support (ε : ℤ) (x : Vec α) (l : List (Finset α))
    (hp : ∀ S ∈ l, 0 < ε * D.degree S) (R : Finset α)
    (hne : R ≠ ∅) (hr : ε * D.degree R ≤ 0) :
    D.product x l unitVector R = 0 := by
  revert hp R
  induction l with
  | nil =>
    intro _ R hne _
    simp [unitVector, hne]
  | cons S l ih =>
    intro hp R hne hr
    have hs := hp S (by simp)
    have hl : ∀ T ∈ l, 0 < ε * D.degree T := fun T hT => hp T (by simp [hT])
    have h0 := ih hl R hne hr
    by_cases h : S ⊆ R
    · have hd := congrArg (ε * ·) (D.degree_split h)
      rw [mul_add] at hd
      have hn : ε * D.degree (R \ S) < 0 := by omega
      have he : R \ S ≠ ∅ := by
        intro he
        simp [he, degree] at hn
      have h1 := ih hl (R \ S) he hn.le
      simp [factor, N, h, h0, h1]
    · simp [factor, N, h, h0]

/-- At degree one a product of positive factors has only its single
R-factor contribution. The list may omit R, in which case the entry is zero. -/
theorem product_primitive (x : Vec α) (l : List (Finset α))
    (hp : ∀ S ∈ l, 0 < D.degree S) (hd : l.Nodup) (R : Finset α)
    (hr : D.degree R = 1) :
    D.product x l unitVector R = if R ∈ l then D.m * x R else 0 := by
  have hne : R ≠ ∅ := by
    intro he
    simp [he, degree] at hr
  revert hp hd
  induction l with
  | nil =>
    intro _ _
    simp [unitVector, hne]
  | cons S l ih =>
    intro hp hd
    have hs := hp S (by simp)
    have hl : ∀ T ∈ l, 0 < D.degree T := fun T hT => hp T (by simp [hT])
    obtain ⟨hn, hnd⟩ := List.nodup_cons.mp hd
    have h0 := ih hl hnd
    by_cases he : R = S
    · subst S
      simp [factor, N, h0, hn, D.z_self, hr, D.product_origin, mul_comm]
    · have hz : D.N S (D.product x l unitVector) R = 0 := by
        by_cases h : S ⊆ R
        · have hh := D.degree_split h
          have hn' : R \ S ≠ ∅ := by
            intro hem
            have heq := Finset.sdiff_union_of_subset h
            rw [hem, Finset.empty_union] at heq
            exact he heq.symm
          have h1 := D.product_support 1 x l (by simpa using hl) (R \ S) hn'
            (by rw [one_mul]; omega)
          simp [N, h, h1]
        · simp [N, h]
      simp [factor, hz, h0, he]

end Form
end BLMMRPrimitive.Flags
