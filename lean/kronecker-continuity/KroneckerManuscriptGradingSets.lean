import KroneckerNaturalPathGradings

/-!
# Bounded gradings and their color sets

The underlying gradings take arbitrary natural values. The named sets impose the manuscript
grade bound and connectedness conditions explicitly.

PDF references:
- Definition 2.4 (`def:colored-grading`, p. 5)
- Definition 2.12 (`def:connected-grading`, p. 10)
-/
set_option autoImplicit false
noncomputable section
namespace KroneckerNaturalPathGradings
open KroneckerPaperPaths

/-- Definition 2.4(2). The type of nonnegative integral gradings on U. -/
abbrev G (U : TNEPath) := Grading U

/-- Definition 2.4(2). The set of gradings with all grades at most h. -/
def G_h (U : TNEPath) (h : ℕ) : Set (G U) := {g | ∀ e, g e ≤ h}

/-- Definition 2.4(2). The signed difference of the two grades at e, computed in ℤ. -/
def Diff (U : TNEPath) (g h : G U) (e : GeomEdge U) : ℤ :=
  (g e : ℤ) - (h e : ℤ)

@[simp] theorem Diff_self (U : TNEPath) (g : G U) (e : GeomEdge U) :
    Diff U g g e = 0 := sub_self _

theorem Diff_nonneg_iff (U : TNEPath) (g h : G U) (e : GeomEdge U) :
    0 ≤ Diff U g h e ↔ h e ≤ g e := by
  unfold Diff
  omega

theorem Diff_zero_iff (U : TNEPath) (g h : G U) (e : GeomEdge U) :
    Diff U g h e = 0 ↔ g e = h e := by
  unfold Diff
  omega

theorem Diff_recovery (U : TNEPath) (g h : G U) (e : GeomEdge U) :
    (g e : ℤ) = (h e : ℤ) + Diff U g h e := by
  unfold Diff
  omega

theorem Diff_add (U : TNEPath) (g h k : G U) (e : GeomEdge U) :
    Diff U g k e = Diff U g h e + Diff U h k e := by
  unfold Diff
  omega

/-- Definition 2.4(4). The type of color functions for g with parameter m. -/
abbrev Col (U : TNEPath) (g : G U) (m : ℕ) := ColorFiber m g

/-- Definition 2.12. Connected gradings and surplus. -/
def CtdG (U : TNEPath) : Set (G U) := {g | ConnectedGrading g}

/-- Definition 2.12. Connected gradings and surplus. -/
def CtdG_h (U : TNEPath) (h : ℕ) : Set (G U) := CtdG U ∩ G_h U h

@[simp] theorem mem_G_h {U : TNEPath} {g : G U} {h : ℕ} :
    g ∈ G_h U h ↔ ∀ e, g e ≤ h := Iff.rfl

@[simp] theorem mem_CtdG {U : TNEPath} {g : G U} :
    g ∈ CtdG U ↔ ConnectedGrading g := Iff.rfl

@[simp] theorem mem_CtdG_h {U : TNEPath} {g : G U} {h : ℕ} :
    g ∈ CtdG_h U h ↔ ConnectedGrading g ∧ ∀ e, g e ≤ h := Iff.rfl

theorem Col_nonempty_iff {U : TNEPath} (g : G U) (m : ℕ) :
    Nonempty (Col U g m) ↔ g ∈ G_h U m :=
  colorFiber_nonempty_iff g

theorem mem_CtdG_h_of_color {U : TNEPath} {g : G U} {m : ℕ}
    (hg : g ∈ CtdG U) (c : Col U g m) : g ∈ CtdG_h U m :=
  ⟨hg, color_grade_le c⟩

theorem connectedColorings_spec {m d : ℕ} {U : TNEPath}
    (c : ColoredGrading m U) :
    (ConnectedGrading c.1 ∧ Surp U c.1 = (d : ℤ)) ↔
      c.1 ∈ CtdG_h U m ∧ Surp U c.1 = (d : ℤ) := by
  constructor
  · rintro ⟨hc, hd⟩
    exact ⟨mem_CtdG_h_of_color hc c.2, hd⟩
  · rintro ⟨⟨hc, _⟩, hd⟩
    exact ⟨hc, hd⟩

/-- The uncolored summation domain of Lemma 2.15 (`lem:colored-weight`, p. 11). -/
abbrev GradingsAtSurplus (m : ℕ) (U : TNEPath) (d : ℕ) :=
  {g : Grading U // g ∈ CtdG_h U m ∧ Surp U g = (d : ℤ)}

section
local instance edgeFintype (U : TNEPath) : Fintype (GeomEdge U) :=
  Fintype.ofEquiv (Edge U) (edgeEquiv U)

local instance gradingFintype (m : ℕ) (U : TNEPath) (d : ℕ) :
    Fintype (GradingsAtSurplus m U d) := by
  classical
  let encode : GradingsAtSurplus m U d → (GeomEdge U → Fin (m+1)) :=
    fun g e => ⟨g.val e, Nat.lt_succ_of_le (g.property.1.2 e)⟩
  refine Fintype.ofInjective encode ?_
  intro g h he
  apply Subtype.ext
  funext e
  exact congrArg Fin.val (congrFun he e)

/-- Lemma 2.15. Group connected colored gradings by their underlying grading. -/
def connectedColorFibers (m : ℕ) (U : TNEPath) (d : ℕ) :
    ConnectedColorings m U d ≃ (g : GradingsAtSurplus m U d) × Col U g.val m where
  toFun c := ⟨⟨c.val.1, (connectedColorings_spec c.val).mp c.property⟩, c.val.2⟩
  invFun x := ⟨⟨x.1.val, x.2⟩, ⟨x.1.property.1.1, x.1.property.2⟩⟩
  left_inv c := by rcases c with ⟨⟨g, c⟩, h⟩; rfl
  right_inv x := by rcases x with ⟨⟨g, h⟩, c⟩; rfl

/-- Lemma 2.15 (`lem:colored-weight`, p. 11). Sum over connected gradings
of surplus `d`, counting the colorings by a product over geometric edges. -/
theorem connectedCount_binomial_sum (m : ℕ) (U : TNEPath) (d : ℕ) :
    connectedCount m U d =
      (∑ g : GradingsAtSurplus m U d, Nat.card (Col U g.val m)) ∧
    connectedCount m U d =
      ∑ g : GradingsAtSurplus m U d, ∏ e : GeomEdge U, m.choose (g.val e) := by
  classical
  let palette (g : GradingsAtSurplus m U d) := (e : GeomEdge U) → Fin (m.choose (g.val e))
  let colors (g : GradingsAtSurplus m U d) : palette g ≃ Col U g.val m :=
    Equiv.piCongrRight fun e => KroneckerPaper.paperColorEquiv (m.choose (g.val e))
  let grouping := (connectedColorFibers m U d).trans
    (Equiv.sigmaCongrRight fun g => (colors g).symm)
  have hsum : connectedCount m U d =
      ∑ g : GradingsAtSurplus m U d, Fintype.card (palette g) := by
    rw [connectedCount, Nat.card_congr grouping, Nat.card_eq_fintype_card, Fintype.card_sigma]
  constructor
  · rw [hsum]
    apply Finset.sum_congr rfl
    intro g _
    rw [← Nat.card_congr (colors g), Nat.card_eq_fintype_card]
  · simpa only [palette, Fintype.card_pi, Fintype.card_fin] using hsum

end
end KroneckerNaturalPathGradings

