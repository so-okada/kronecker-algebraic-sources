import Lake
open Lake DSL

package kroneckerAlgebraic where
  allowNonModules := true

-- The two Kronecker packages share the local selections in lean/vendor.
-- PublishedInputs imports the Gelfond–Schneider theorem from TauCeti.
-- See ../vendored-sources.json for revisions and Git blob hashes.
require kroneckerModuliEuler from "../kronecker-continuity"
require TauCeti from "../vendor/tauceti"

@[default_target]
lean_lib KroneckerAlgebraic
