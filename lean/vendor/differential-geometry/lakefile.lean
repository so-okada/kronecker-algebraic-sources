import Lake
open Lake DSL

package DifferentialGeometry

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "b19a33db3379b26e9dd8e640ee93c4f0548fca0a"

lean_lib DifferentialGeometry where
  globs := #[.submodules `DifferentialGeometry]
