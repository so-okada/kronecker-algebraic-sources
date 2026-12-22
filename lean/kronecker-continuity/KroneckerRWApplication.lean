import KroneckerRWEulerPrime

/-! Application to the canonical production geometry, with the parameters
of Theorem 12.1. Check the transitive imports recorded by Lean. -/
noncomputable section
set_option autoImplicit false

open Lean in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    if m == `KroneckerBLMMRCanonicalPrimitive || m == `KroneckerFiniteCoefficientIntegration ||
        m == `KroneckerPublishedInputBoundary then
      throwError "Disallowed production import {m}"
  let target := `KroneckerFiniteEnumerationSourceSplit.reineke_weist_theorem_12_1
  unless (env.find? target).any (fun c => match c with | .thmInfo _ => true | _ => false) do
    throwError "Expected a theorem for {target}"
  logInfo m!"Checked {env.header.moduleNames.size} imports of the application"

namespace TorusLocalization
open KroneckerFiniteEnumerationSourceSplit

/-- The full equality, instantiated with the canonical quotient. -/
theorem canonical_rw (m a b k : ℕ) (hm : 3 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hk : 0 < k) :
    bipartiteSum m (k*a) (k*b) =
      (m : ℤ) * KroneckerCitedGeometry.geometry.euler
        (KroneckerAllMPublishedDatum.datum m (k*b) (k*a)) :=
  reineke_weist_theorem_12_1 KroneckerCitedGeometry.geometry m a b k hm ha hb hc hk

end TorusLocalization
