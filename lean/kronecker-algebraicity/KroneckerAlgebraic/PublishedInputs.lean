import KroneckerAlgebraic.CycleSystem
import KroneckerAlgebraic.NotarantonioYurkevich
import KroneckerAlgebraic.RadiusTransfer
import TauCeti.NumberTheory.Transcendental.GelfondSchneider.Theorem

set_option autoImplicit false

/-! Lemma 4.9 uses the proof in `KroneckerAlgebraic.NotarantonioYurkevich`.
Proposition 7.1 uses the Tau Ceti theorem `TauCeti.transcendental_rpow`.
The continuity project proves the coprime slope theorem and supplies the profile.
See `lean/EXTERNAL-INPUTS.md` for the sources and scope of these results. -/
namespace KroneckerAlgebraic.PublishedInputs

/-- Notarantonio–Yurkevich, Theorem 1.3, for Lemma 4.9, Claim 2. We use ℚ,
zero initial polynomials, divided differences at zero and no explicit t in Q.
See `system_existsUnique` for existence and uniqueness.
https://escholarship.org/content/qt58x5z12z/qt58x5z12z.pdf#page=6 -/
theorem notarantonio_yurkevich : NotarantonioYurkevich :=
  NY.notarantonio_yurkevich

/-- Positive real-base Gelfond–Schneider for Proposition 7.1. See Baker,
`Transcendental Number Theory`, p. 10, https://doi.org/10.1017/CBO9780511565977.

The formal source is `TauCeti.transcendental_rpow` in
`TauCeti/NumberTheory/Transcendental/GelfondSchneider/Theorem.lean`.
The Tau Ceti contributors release this material under Apache 2.0.
All 280 modules in this proof's Tau Ceti import graph match
https://github.com/TauCetiProject/TauCeti at `8da081f38942c3b2b4930ac863f772106d6ef9d8`.
Continuity supplies 95 of these files. Algebraicity adds the other 185.
See `lean/vendored-sources.json` and `lean/vendor/tauceti/PROVENANCE.md`
for the combined sources. -/
theorem gelfond_schneider : GelfondSchneider := by
  intro a b ha0 ha1 ha hb hirr
  exact TauCeti.transcendental_rpow ha hb ha0 ha1 hirr

end KroneckerAlgebraic.PublishedInputs
