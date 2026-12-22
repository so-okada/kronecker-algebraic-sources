import KroneckerWeistAdjacentPairMachine
import KroneckerWeistAdjacentFrame

/-! Split a coloring at its first pair without changing the production word. -/
set_option autoImplicit false
noncomputable section
namespace WeistAdjacent
open KroneckerStack KroneckerColoring
open scoped Classical

variable (m n : ℕ)

def mark (P : Prop) : ℝ := if P then 1 else 0

theorem add_pair (i j : Palette m) (g : Coloring m n) :
    word alternating (Fin.cons i (Fin.cons j g) : Coloring m (n+2)) =
      Edge.H (grade i) :: Edge.V (grade j) :: word alternating g := by
  have ht (k : ℕ) : alternating (k+1+1) = alternating k := by
    simp [alternating, Nat.add_assoc]
  simp only [word, List.ofFn_succ, Fin.val_succ, Fin.cons_succ, Fin.cons_zero, ht]
  rfl

theorem head_sum (P : List Edge → Prop) :
    (∑ g : Coloring m (n+1+(n+1)), mark (P (word alternating g))) =
      ∑ i : Palette m, ∑ j : Palette m, ∑ g : Coloring m (n+n),
        mark (P (.H (grade i) :: .V (grade j) :: word alternating g)) := by
  rw [show n+1+(n+1)=n+n+2 by omega]
  let e : Palette m × Palette m × Coloring m (n+n) ≃ Coloring m (n+n+2) :=
    (Equiv.prodCongr (Equiv.refl _) (Fin.consEquiv fun _ : Fin (n+n+1) => Palette m)).trans
      (Fin.consEquiv fun _ : Fin (n+n+2) => Palette m)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun g _ => ?_
  change mark (P (word alternating (Fin.cons i (Fin.cons j g) : Coloring m (n+n+2)))) = _
  rw [add_pair]

def ways (p : Option Position) : ℝ :=
  ∑ g : Coloring m (n+n), mark (finishes p (word alternating g))

theorem ways_succ (p : Position) :
    ways m (n+1) (some p) =
      ∑ i : Palette m, ∑ j : Palette m, ways m n (nextPair p (grade i) (grade j)) := by
  unfold ways
  rw [head_sum]
  simp_rw [finishes_cons]

theorem ways_nil (p : Position) : ways m 0 (some p) = mark (won p) := by
  simp [ways, word, finishes, execute, show decode p = ⟨1, []⟩ ↔ won p from decode_won p]

theorem ways_none : ways m n none = 0 := by simp [ways, mark, finishes]

theorem count_succ : (count m (n+1) : ℝ) =
    ∑ i : Palette m, ∑ j : Palette m, ways m n (firstPair (grade i) (grade j)) := by
  trans ∑ g : Coloring m (n+1+(n+1)), mark (NodeRun (word alternating g) 0)
  · unfold count
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have he (g : Coloring m (n+1+(n+1))) :
        Connected m (word alternating g) 0 ↔ NodeRun (word alternating g) 0 :=
      connected_iff.trans (and_iff_left (word_grade_bounds alternating g))
    simp [mark, he]
  · rw [head_sum m n (fun es => NodeRun es 0)]
    unfold ways
    simp_rw [first_correct]

end WeistAdjacent
