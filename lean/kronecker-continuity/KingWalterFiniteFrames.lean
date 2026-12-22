import KingWalterBundles
import KingWalterCompact
import KingWalterColumns
import Mathlib.Topology.UrysohnsLemma
import StableQuotientTopology

/-! Continuous generators for the vertex bundles over a compact presentation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum
open scoped Topology Matrix
variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)

def SupportsFrames {n : ℕ} (c : Fin n → Y) (f : Fin n → C(Y,ℝ)) : Prop :=
  (∀ j, tsupport (f j) ⊆ sectionDomain D hz P (c j)) ∧ ∀ x, ∃ j, f j x ≠ 0

theorem finite_frames [CompactSpace Y] [T2Space Y] :
    ∃ n : ℕ, ∃ c : Fin n → Y, ∃ f : Fin n → C(Y,ℝ), SupportsFrames D hz P c f := by
  classical
  have ex (x : Y) : ∃ f : C(Y,ℝ), tsupport f ⊆ sectionDomain D hz P x ∧ f x ≠ 0 := by
    obtain ⟨ho,hx,_⟩ := sectionDomain_spec D hz P x
    obtain ⟨f,hf,_,hs,_⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
      (isCompact_singleton (x := x)) ho (Set.singleton_subset_iff.mpr hx)
    exact ⟨f,hs,by rw [show f x = 1 from hf (Set.mem_singleton x)]; exact one_ne_zero⟩
  choose g hg hp using ex
  let U (x : Y) := {y | g x y ≠ 0}
  have hU (x : Y) : IsOpen (U x) := isOpen_ne_fun (g x).continuous continuous_const
  have hu : Set.univ ⊆ ⋃ x, U x := fun x _ => Set.mem_iUnion.mpr ⟨x,hp x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU hu
  let e := (Fintype.equivFin s).symm
  refine ⟨_, fun j => (e j).val,fun j => g (e j).val,fun j => hg _,fun x => ?_⟩
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hys,hxy⟩ := Set.mem_iUnion.mp hy
  obtain ⟨j,hj⟩ := e.surjective ⟨y,hys⟩
  exact ⟨j,by change g (e j).val x ≠ 0; rw [hj]; exact hxy⟩

variable {α : D.V → ℤ} (hα : degree D α = 1) {n : ℕ}
  (c : Fin n → Y) (f : Fin n → C(Y,ℝ)) (hf : SupportsFrames D hz P c f)

def frameBlock (v : D.V) (i : Y) (j : Fin n) (x : Y) : SquareMatrix (D.dimension v) :=
  (f j x : ℂ) • (transition D hz P hα (c j) i x v).val

include hf in
theorem frameBlock_continuous (v : D.V) (i : Y) (j : Fin n) :
    ContinuousOn (frameBlock D hz P hα c f v i j) (sectionDomain D hz P i) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  by_cases h : x ∈ tsupport (f j)
  · have ho : IsOpen (overlap D hz P (c j) i) :=
      (sectionDomain_spec D hz P (c j)).1.inter (sectionDomain_spec D hz P i).1
    exact (Complex.continuous_ofReal.comp (f j).continuous).continuousAt.smul
      ((transition_continuous D hz P hα (c j) i v).continuousAt (ho.mem_nhds ⟨hf.1 j h,hx⟩))
  · have he : (f j : Y → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp h
    apply (continuousAt_const (y := (0 : SquareMatrix (D.dimension v)))).congr
    filter_upwards [he] with y hy
    change f j y = 0 at hy
    simp [frameBlock,hy]

include hf in
theorem frameBlock_change (v : D.V) (i k : Y) (j : Fin n) (x : Y)
    (hi : x ∈ sectionDomain D hz P i) (hk : x ∈ sectionDomain D hz P k) :
    (transition D hz P hα i k x v).val * frameBlock D hz P hα c f v i j x =
      frameBlock D hz P hα c f v k j x := by
  by_cases hj : f j x = 0
  · simp [frameBlock,hj]
  have hx : x ∈ sectionDomain D hz P (c j) := hf.1 j (subset_closure hj)
  unfold frameBlock
  rw [Matrix.mul_smul, transition_comp D hz P hα (c j) i k x hx hi hk]
  rfl

include hf in
theorem frameBlock_full (v : D.V) (i x : Y) :
    ∃ j, IsUnit (frameBlock D hz P hα c f v i j x) := by
  obtain ⟨j,hj⟩ := hf.2 x
  have hn : (f j x : ℂ) ≠ 0 := by exact_mod_cast hj
  refine ⟨j,?_⟩
  let A := transition D hz P hα (c j) i x v
  let u := Units.map (Matrix.scalar (Fin (D.dimension v))).toMonoidHom (Units.mk0 _ hn)
  have he : frameBlock D hz P hα c f v i j x = u.val * A.val := by
    change (f j x : ℂ) • A.val = Matrix.diagonal (fun _ => (f j x : ℂ)) * A.val
    ext a b
    rw [Matrix.diagonal_mul]
    rfl
  rw [he]
  exact u.isUnit.mul A.isUnit

end KingWalterExperiment
