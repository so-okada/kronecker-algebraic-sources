import KroneckerAlgebraic.Manuscript
import KroneckerReinekePresentedFamily

/-!
# Theorem 1.1 for King's analytic stable image

This supplement uses the presentations and Euler comparison of
`KroneckerReinekePresentedFamily` on positive coprime dimensions.
The transfer below follows `KroneckerReadableMain.theorem_1_1_of_presentation`
in both directions to identify the value of any analytic joint limit.
The orbit-space theorem in `Manuscript` is independent of this module.
-/
set_option autoImplicit false
noncomputable section
namespace KroneckerAlgebraic.Manuscript
open KroneckerManuscriptTarget KroneckerManuscriptCorollaries KroneckerLogic
open KroneckerScopedCanonicalPublishedEuler KroneckerReadableMain

private theorem transport_joint {A B : ModuliFamily} {m : ℕ} {r L : ℝ}
    (compare : ∀ a b, Allowed B m a b → Allowed A m a b ∧ euler B m a b = euler A m a b)
    (h : JointLimit (height (M := A) (m := m)) slope value r L) :
    JointLimit (height (M := B) (m := m)) slope value r L := by
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := h ε hε
  refine ⟨δ, hδ, N, ?_⟩
  intro x hx hs
  obtain ⟨ha, he⟩ := compare _ _ x.property
  -- The two dimensions have the same height and slope by definition.
  -- Their normalized logarithms agree by the Euler comparison.
  let y : Dimension A m := ⟨x.val, ha⟩
  have hv : value x = value y :=
    congrArg (fun z : ℤ => Real.log (z : ℝ) / x.val.1) he
  rw [hv]
  exact hN y hx hs

/-- Equation (1.4). The analytic stable image has the same joint limit as
the orbit quotient at each real slope in the closed root interval. -/
theorem analytic_joint_iff (m : ℕ) (hm : 3 ≤ m) (r L : ℝ) (hr : r ∈ interval m) :
    JointLimit (height (M := Reineke.King.family) (m := m)) slope value r L ↔
      Fm m hm r = L := by
  have compare (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : Nat.Coprime a b) :
      (Nonempty ((family geometry).space m a b) ↔ Nonempty (Reineke.King.family.space m a b)) ∧
      euler Reineke.King.family m a b = euler (family geometry) m a b := by
    let e := (Reineke.King.familyPresentation m ha hb hc).comparison
    exact ⟨⟨fun x => x.map e, fun x => x.map e.symm⟩, Reineke.King.family_euler m ha hb hc⟩
  constructor
  · intro h
    apply profile_eq_of_joint m hm r L hr
    refine transport_joint ?_ h
    rintro a b ⟨ha, hb, hc, hn⟩
    obtain ⟨hne, he⟩ := compare a b ha hb hc
    exact ⟨⟨ha, hb, hc, hne.mp hn⟩, he.symm⟩
  · rintro rfl
    refine transport_joint ?_ (profile_joint m hm r hr)
    rintro a b ⟨ha, hb, hc, hn⟩
    obtain ⟨hne, he⟩ := compare a b ha hb hc
    exact ⟨⟨ha, hb, hc, hne.mpr hn⟩, he⟩

/-- Supplement to Theorem 1.1. For King's analytic family the joint limit
exists, and the exponential of every such limit at a rational slope is algebraic. -/
theorem theorem_1_1_analytic (m : ℕ) (hm : 3 ≤ m) (r : ℚ) (hr : (r : ℝ) ∈ interval m) :
    JointLimit (height (M := Reineke.King.family) (m := m)) slope value r (Fm m hm r) ∧
    ∀ L : ℝ, JointLimit (height (M := Reineke.King.family) (m := m)) slope value r L →
      IsAlgebraic ℚ (Real.exp L) := by
  refine ⟨(analytic_joint_iff m hm r _ hr).mpr rfl, ?_⟩
  intro L h
  rw [← (analytic_joint_iff m hm r L hr).mp h]
  exact KroneckerAlgebraic.Manuscript.theorem_1_1 m hm r hr

end KroneckerAlgebraic.Manuscript
