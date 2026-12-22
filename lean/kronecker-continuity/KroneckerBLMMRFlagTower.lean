import KroneckerBLMMRFlagProjective

/-!
# The Euler multiplier for a tower of projective bundle formulas

Choosing one line at a time decreases the rank by one. The inputs are
the Betti number formulas at the successive stages, including a
degreewise comparison at the endpoint.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerOrdinarySingularEuler

/-- Betti data of successive projectivizations, with a degreewise
identification of the final space. -/
inductive FlagTower : ℕ → TopCat.{0} → TopCat.{0} → Prop
  | zero {X Y} (hx : Admissible X) (hy : Admissible Y) (he : ∀ i, betti Y i = betti X i) :
      FlagTower 0 X Y
  | step {n X Y Z} (hx : Admissible X) (hy : Admissible Y)
      (h : ProjectiveRanks (n+1) X Y) (tail : FlagTower n Y Z) : FlagTower (n+1) X Z

variable {a b : ℕ} {X Y Z : TopCat.{0}}

theorem FlagTower.target (h : FlagTower a X Y) : Admissible Y := by
  induction h with
  | zero _ hy _ => exact hy
  | step _ _ _ _ ih => exact ih

theorem FlagTower.euler (h : FlagTower a X Y) (hx : Admissible X) (hy : Admissible Y) :
    ordinaryEuler Y hy = (a.factorial : ℤ) * ordinaryEuler X hx := by
  induction h with
  | zero _ _ he =>
    have hb := funext he
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, ordinaryEuler, hb]
  | @step n U V W hu hv hp _ ih =>
    rw [ih hv hy, euler_projective hu hv hp, Nat.factorial_succ, Nat.cast_mul]
    ring

theorem flag_fibre_euler (h : FlagTower a X Y) (k : FlagTower b Y Z) (hx : Admissible X) :
    ordinaryEuler Z k.target = (a.factorial : ℤ) * (b.factorial : ℤ) * ordinaryEuler X hx := by
  rw [k.euler h.target k.target, h.euler hx h.target]
  ring

end BLMMRPrimitive.Flags
