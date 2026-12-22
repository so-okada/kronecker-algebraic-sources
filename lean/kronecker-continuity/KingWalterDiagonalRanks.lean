import KingWalterBallRanks

/-! The punctured slice and the complement of its diagonal have the same
rational Betti numbers. The proof computes each by real coordinate cuts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace KingWalterExperiment
open Module KroneckerScopedModuli

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev OffDiagonal (X : Type) := {p : X × X // p.1 ≠ p.2}

def offDiagonalHomeo (e : X ≃ₜ Y) : OffDiagonal X ≃ₜ OffDiagonal Y :=
  (e.prodCongr e).subtype (fun _ => not_congr (e.injective.eq_iff).symm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem diagonal_convex_ranks (B : Set E) (hb : Convex ℝ B) (ho : IsOpen B) (hz : (0 : E) ∈ B) :
    PunctureRanks (OffDiagonal B) (finrank ℝ E) := by
  let L := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
  have hl : Function.Surjective L := fun z => ⟨(z,0),sub_zero z⟩
  let C := B ×ˢ B
  let T := C ∩ {p | L p ≠ 0}
  have ht : PunctureRanks T (finrank ℝ E) :=
    normal_fiber_ranks L hl C (hb.prod hb) (ho.prod ho) ⟨hz,hz⟩
  let e := Homeomorph.Set.prod B B
  have h (p : C) : p.val ∈ T ↔ (e p).1 ≠ (e p).2 := by
    change p.val ∈ C ∧ p.val.1 - p.val.2 ≠ 0 ↔ _
    rw [and_iff_right p.property, sub_ne_zero]
    exact not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let e' : (Subtype.val ⁻¹' T : Set C) ≃ₜ OffDiagonal B := e.subtype h
  let a := KingDimcaExperiment.subsetPreimageHomeomorph C T Set.inter_subset_left
  exact punctureRanks_homeo (e'.symm.trans a) ht

end KingWalterExperiment
