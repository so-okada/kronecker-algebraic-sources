import KroneckerBLMMRCanonicalPrimitive
import KroneckerBLMMRThreeArrows

/-!
# Values of the ordinary Euler characteristic from the primitive coefficient

Use the small, independently calculated coefficient tables to test
the order of the two vertices and the factor of m in the theorem.
-/

set_option autoImplicit false
namespace BLMMRPrimitive

theorem euler_two_three {m : ℕ} (hm : 3 ≤ m) :
    (topEuler m 2 3 : ℚ) = (m : ℚ) * ((m : ℚ) - 1) * (3*(m : ℚ)^2 - 5*m + 1) / 6 := by
  have hn : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  apply mul_left_cancel₀ hn
  exact (canonical_primitive (a := 2) (b := 3) hm (by decide) (by decide) (by decide)).symm.trans
    (coefficient_first_core_normalized hm)

theorem three_arrow_values : topEuler 3 2 3 = 13 ∧ topEuler 3 3 4 = 68 := by
  apply ThreeArrows.through_fifteen.mp
  intro a b ha hb hc _
  exact canonical_primitive (by decide) ha hb hc

end BLMMRPrimitive

-- Inspect the imports recorded by Lean before importing any downstream application.
open Lean in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    if m == `KroneckerFiniteCoefficientIntegration || m == `KroneckerPublishedInputBoundary ||
        m == `KroneckerRWEulerPrime || m == `KroneckerWeistLocalization ||
        m == `KroneckerReadableMain then
      throwError "Disallowed import in the primitive proof: {m}"
  for target in [`BLMMRPrimitive.Flags.flag_comparison, `BLMMRPrimitive.canonical_primitive,
      `BLMMRPrimitive.primitive_coefficient, `KroneckerFiniteCoefficientIntegration.finite_enumeration] do
    unless (env.find? target).any (fun c => match c with | .thmInfo _ => true | _ => false) do
      throwError "Expected a theorem for {target}"
  logInfo m!"Checked the primitive coefficient theorems and {env.header.moduleNames.size} imports"
