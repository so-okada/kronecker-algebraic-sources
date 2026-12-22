import KroneckerReinekeBlockSeparation
import KroneckerReinekeHomogeneousSeparation

/-! For every positive dimension pair, stable orbits are separated by
the King character of a fixed degree. This also covers a single orbit,
where pairwise separation alone would be vacuous.

For the stable comparison in §2.1, the nonvanishing condition defines the
projection and separation identifies its fibres with orbits.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false

namespace Reineke.Coordinates
open Reineke.Incidence Reineke.Block KroneckerAllMPublishedDatum
open KroneckerFiniteQuiverHom KroneckerReflectionPairModel KroneckerPublishedModuli
open KroneckerRingQuiverFamilies KroneckerOrdinarySingularEuler Module Topology

variable {m a b : ℕ}

theorem homogeneous_separation (m : ℕ) (ha : 0 < a) (hb : 0 < b) :
    HomogeneousSeparation (datum m a b) := by
  intro M N h
  obtain ⟨f,hf,hf'⟩ := det_separates ha hb M N.val (unlinked h)
  exact ⟨degree a, Nat.succ_pos _, f,hf,hf'⟩

theorem separates (m : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Separates (datum m a b) :=
  separates_of_homogeneous (homogeneous_separation m ha hb)

theorem nonvanishing (ha : 0 < a) (hb : 0 < b) (M : Matrices (datum m a b)) :
    ∃ f : Form (datum m a b) (degree a), readForm f M ≠ 0 := by
  let N : Ambient (datum m a b) := 0
  have hu : Unlinked (pair N) (pair M.val) := by
    intro f g h
    by_contra hf
    let U := LinearMap.range f
    have hpos : 0 < finrank ℂ U := Nat.pos_of_ne_zero fun h0 =>
      hf (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
    have hle : finrank ℂ U ≤ a := by simpa [Space] using U.finrank_le
    have hi : PairInvariant (pair M.val) U ⊥ := by
      rintro j _ ⟨x,rfl⟩
      change pair M.val j (f x) = 0
      rw [← h]
      have hz : pair N j x = 0 := by
        change Matrix.toLin' (0 : Matrix (Fin b) (Fin a) ℂ) x = 0
        rw [map_zero]
        rfl
      rw [hz,map_zero]
    have hs := stable_pair M U ⊥ hi (by omega) (by simp; omega)
    simp at hs
    exact (not_lt_of_ge (by positivity)) hs
  obtain ⟨f,hf,_⟩ := det_separates ha hb M N hu
  exact ⟨f,hf⟩

end Reineke.Coordinates
