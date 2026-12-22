import KroneckerBLMMRFlagOperators

/-!
# Uniqueness for the labelled equation

In Equation (13) of the flag proof notes linked from ../BLMMR-PRIMITIVE.md, each factor has diagonal one on the subset
lattice. Thus the difference of two input vectors that agree on all proper
subsets is unchanged at the given subset. The two support conditions
then determine both entries by induction on cardinality.
-/

set_option autoImplicit false

namespace BLMMRPrimitive.Flags.Form

variable {α : Type*} (D : Form α) [DecidableEq α]

/-- The support conditions, constants and labelled equation on subsets of L.
At a nonempty subset of degree zero both entries must vanish. -/
structure BalancedPair (L : Finset α) (A B : List (Finset α))
    (x y u v : Vec α) : Prop where
  origin : u ∅ = 1 ∧ v ∅ = 1
  plus : ∀ R ⊆ L, R ≠ ∅ → D.degree R ≤ 0 → u R = 0
  minus : ∀ R ⊆ L, R ≠ ∅ → 0 ≤ D.degree R → v R = 0
  equation : ∀ R ⊆ L, D.product x A u R = D.product y B v R

/-- A product has diagonal one even for lists with repeated or empty labels.
An empty label has zero multiplier. A nonempty one contributing at R
reads the input at the proper subset R \ S. -/
theorem product_sub_of_agree (x : Vec α) (A : List (Finset α))
    (u u' : Vec α) (R : Finset α)
    (h : ∀ T ⊆ R, T.card < R.card → u T = u' T) :
    D.product x A u R - D.product x A u' R = u R - u' R := by
  induction A generalizing R with
  | nil => rfl
  | cons S A ih =>
    have main := ih R h
    have off : D.N S (D.product x A u) R = D.N S (D.product x A u') R := by
      by_cases hs : S = ∅
      · subst S
        simp [N, z, degree, skew, B]
      by_cases hr : S ⊆ R
      · have hsub : R \ S ⊆ R := fun _ hi => (Finset.mem_sdiff.mp hi).1
        have hne : R \ S ≠ R := by
          obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hs
          intro he
          have hf : i ∈ R \ S := by rw [he]; exact hr hi
          exact (Finset.mem_sdiff.mp hf).2 hi
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        have hd := ih (R \ S) (fun T ht hc =>
          h T (fun _ hi => hsub (ht hi)) (lt_trans hc hlt))
        rw [h _ hsub hlt, sub_self] at hd
        have heq := sub_eq_zero.mp hd
        simp only [N, ite_eq_left hr, heq]
      · simp only [N, ite_eq_right hr]
    simp only [product_cons, factor, off]
    omega

/-- Uniqueness requires no condition on the lists and no genericity of
the degrees. Only entries indexed by subsets of L enter the proof. -/
theorem balanced_unique {L : Finset α} {A B : List (Finset α)}
    {x y u v u' v' : Vec α} (h1 : D.BalancedPair L A B x y u v)
    (h2 : D.BalancedPair L A B x y u' v') (R : Finset α) (hR : R ⊆ L) :
    u R = u' R ∧ v R = v' R := by
  have hzero : u ∅ = u' ∅ ∧ v ∅ = v' ∅ :=
    ⟨h1.origin.1.trans h2.origin.1.symm, h1.origin.2.trans h2.origin.2.symm⟩
  suffices hs : ∀ n : ℕ, ∀ T ⊆ L, T.card ≤ n → u T = u' T ∧ v T = v' T from
    hs R.card R hR le_rfl
  intro n
  induction n with
  | zero =>
    intro T _ hc
    have ht : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    rw [ht]
    exact hzero
  | succ n ih =>
    intro T ht hc
    by_cases he : T = ∅
    · rw [he]
      exact hzero
    have lower (S : Finset α) (hs : S ⊆ T) (hlt : S.card < T.card) :
        u S = u' S ∧ v S = v' S :=
      ih S (fun _ hi => ht (hs hi)) (by omega)
    have hu := D.product_sub_of_agree x A u u' T (fun S hs hlt => (lower S hs hlt).1)
    have hv := D.product_sub_of_agree y B v v' T (fun S hs hlt => (lower S hs hlt).2)
    rw [h1.equation T ht, h2.equation T ht] at hu
    have hd := hu.symm.trans hv
    rcases le_total (D.degree T) 0 with h | h
    · have h₁ := h1.plus T ht he h
      have h₂ := h2.plus T ht he h
      exact ⟨h₁.trans h₂.symm, by omega⟩
    · have h₁ := h1.minus T ht he h
      have h₂ := h2.minus T ht he h
      exact ⟨by omega, h₁.trans h₂.symm⟩

end BLMMRPrimitive.Flags.Form
