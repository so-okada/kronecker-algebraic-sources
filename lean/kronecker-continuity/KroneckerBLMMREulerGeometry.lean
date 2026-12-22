import KroneckerBLMMREulerAtlas
import KroneckerBLMMREulerPunctured
import KroneckerBLMMREulerTube
import KroneckerBLMMRFlagOrbits

/-!
# Projective towers and tubular neighbourhoods from local products

All hypotheses here concern open covers, homeomorphisms, or homotopy
equivalences. The projective and punctured affine fibres include rank zero.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KingWalterExperiment KroneckerScopedModuli
open scoped ContinuousMap

structure ComplexTube (X A W : Type) [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace W] where
  U : Set X
  V : Set X
  openU : IsOpen U
  openV : IsOpen V
  cover : U ∪ V = Set.univ
  retract : U ≃ₕ A
  outside : V ≃ₜ W
  rank : ℕ
  punctured : LocalProduct A (U ∩ V : Set X) ({x : Fin rank → ℂ | x ≠ 0} : Set (Fin rank → ℂ))

theorem ComplexTube.euler {X A W : Type} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace W] {a w : ℤ} (t : ComplexTube X A W) (ha : HasEuler A a)
    (hw : HasEuler W w) : HasEuler X (w + a) := by
  have ho := t.punctured.euler ha (punctured_euler t.rank)
  rw [zero_mul] at ho
  exact Tube.euler ⟨t.U,t.V,t.openU,t.openV,t.cover,t.retract,t.outside,ho⟩ ha hw

inductive ProjectiveTower : ℕ → TopCat.{0} → TopCat.{0} → Prop
  | zero {X Y : TopCat.{0}} (e : X ≃ₜ Y) : ProjectiveTower 0 X Y
  | step {n} {X Y Z : TopCat.{0}} (bundle : LocalProduct X Y (lines (n+1)))
      (tail : ProjectiveTower n Y Z) : ProjectiveTower (n+1) X Z

theorem ProjectiveTower.euler (G : Geometry) {n : ℕ} {X Y : TopCat.{0}}
    (p : ProjectiveTower n X Y) {e : ℤ} (hx : HasEuler X e) :
    HasEuler Y ((n.factorial : ℤ)*e) := by
  induction p generalizing e with
  | zero f =>
    rw [Nat.factorial_zero, Nat.cast_one, one_mul]
    exact transfer_euler f.symm hx
  | @step n X Y Z b _ ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm _ (n.factorial : ℤ), mul_assoc]
    exact ih (b.euler hx (lines_euler G (n+1)))

theorem orbitEuler_of_hasEuler {m : ℕ} {L : Finset Label} {X : Set (Blocks m L L)} {k : ℤ}
    (h : HasEuler (orbit X) k) : orbitEuler X = k := by
  obtain ⟨hx,he⟩ := h
  exact (orbitEuler_of_admissible hx).trans he

end BLMMRPrimitive.Flags
end
