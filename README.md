# On Córdova–Shao algebraicity conjecture for $m$-Kronecker quivers and coprime dimensions

[PDF](manuscript/kronecker-algebraic.pdf#page=1) / [TeX source](manuscript/kronecker-algebraic.tex) / [Main Theorem 1.1 in Lean](lean/kronecker-algebraicity/KroneckerAlgebraic/Results.lean#L10-L30) / [Formal statement](lean/kronecker-algebraicity/KroneckerAlgebraic/Manuscript.lean#L84-L85)

## Lean verification

The Lean build passes without `sorry` or `sorryAx`, using only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The source contains no proof-placeholder use of `admit` and no use of `native_decide`.

Compilation verifies the encoded proofs. It does not independently verify the manuscript's prose.

The [verification file](lean/kronecker-algebraicity/audit/Manuscript.lean) prints
the theorem statement and its axiom dependencies.

## Compilation

### Lean

Install [Elan](https://github.com/leanprover/elan) and Git.
Use a checkout with symbolic links enabled.

```bash
git clone https://github.com/so-okada/kronecker-algebraic-sources.git
cd kronecker-algebraic-sources/lean/kronecker-algebraicity
elan toolchain install leanprover/lean4:v4.37.0
lake exe cache get
lake build
lake env lean audit/Manuscript.lean
```

The [toolchain](lean/kronecker-algebraicity/lean-toolchain) pins Lean 4.37.0.
The [manifest](lean/kronecker-algebraicity/lake-manifest.json) pins Mathlib and its dependencies.
The repository includes the [continuity package](lean/kronecker-continuity/).

The Lean code uses modules from [AxiomMath/Weil](https://github.com/AxiomMath/Weil), [DifferentialGeometry](https://github.com/deancureton/differential-geometry), and [TauCeti](https://github.com/TauCetiProject/TauCeti). These modules are in [lean/vendor/](lean/vendor/).

### TeX

With LaTeX, `latexmk`, and Git installed, run these commands.

```bash
git clone https://github.com/so-okada/kronecker-algebraic-sources.git
cd kronecker-algebraic-sources/manuscript
latexmk -pdf -interaction=nonstopmode -halt-on-error kronecker-algebraic.tex
```

## License

This project's own Lean source files (`.lean`) in `lean/`: [Apache 2.0](LICENSES/Apache-2.0.txt).
