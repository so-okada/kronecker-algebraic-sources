import KroneckerReinekeNumericalCriterion

/-! The GIT stable locus for the effective base-change action. Closedness
in the character-semistable locus is expressed by polynomial equations
on the ambient affine space. The stabilizer upstairs is the central
scalar subgroup.

For §2.1, compare King (1994), Definition 2.1 and Proposition 3.1.
The effective stabilizer is trivial here because the full stabilizer is scalar.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false
namespace Reineke.King
open Reineke.Coordinates KroneckerPublishedModuli KroneckerAllMPublishedDatum
open KroneckerStableOrbitEuler KroneckerRingQuiverFamilies KroneckerKingCharacter
open KingWalterExperiment

variable {D : Datum}

def CharacterSemistable (M : Ambient D) : Prop :=
  ∃ n, 0 < n ∧ ∃ f : Form D n, value (D := D) f.poly M ≠ 0

def ClosedOrbit (M : Ambient D) : Prop :=
  ∃ S : Set (MvPolynomial (Entry D) ℂ), ∀ N : Ambient D, CharacterSemistable (D := D) N →
    ((∃ g, basisAction D g M = N) ↔ ∀ p ∈ S, value (D := D) p N = 0)

/-- Section 2.1. Character semistability, a relatively closed orbit and scalar stabilizer. -/
def EffectiveStable (M : Ambient D) : Prop :=
  CharacterSemistable (D := D) M ∧ ClosedOrbit (D := D) M ∧
    ∀ g, basisAction D g M = M → ∃ c : ℂˣ, g = scalarDiagonal D.dimension c

variable {m a b : ℕ}

theorem closed_orbit (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (M : Matrices (datum m a b)) : ClosedOrbit (D := datum m a b) M.val := by
  let D := datum m a b
  refine ⟨{p | ∃ f : Form D (Block.degree a), f.poly = p ∧ readForm f M = 0},?_⟩
  intro N hN
  constructor
  · rintro ⟨g,rfl⟩ p ⟨f,rfl,hf⟩
    change value (D := D) f.poly (gauge D.source D.target D.dimension g M.val) = 0
    rw [f.law,show value (D := D) f.poly M.val = 0 from hf,mul_zero]
  · intro H
    let L : Matrices (datum m a b) := ⟨N,(character_locus ha hb hc N).mpr hN⟩
    change orbitRel D.source D.target D.dimension D.weight M L
    by_contra h
    have hl : ¬ orbitRel D.source D.target D.dimension D.weight L M :=
      fun e => h (orbitRel_symm _ _ _ _ e)
    obtain ⟨f,hf,hf'⟩ := Block.det_separates ha hb L M.val (Block.unlinked hl)
    exact hf (H f.poly ⟨f,rfl,hf'⟩)

/-- Section 2.1. Equivalence of the two stability tests at positive coprime dimensions. -/
theorem effective_stability (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (M : Ambient (datum m a b)) :
    stableAt (datum m a b) M ↔ EffectiveStable (D := datum m a b) M := by
  constructor
  · intro h
    let L : Matrices (datum m a b) := ⟨M,h⟩
    exact ⟨(character_locus ha hb hc M).mp h,closed_orbit ha hb hc L,
      stabilizer_scalar _ (nonzero_of_source m a b ha) L⟩
  · exact fun h => (character_locus ha hb hc M).mpr h.1

end Reineke.King
