import KingWalterPointIndex

/-! The exact local obstruction to a unit evaluation. The punctured
chart has just one generator in the relevant degree. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

theorem rank_one_killed {E F : Type} [AddCommGroup E] [Module ℚ E]
    [FiniteDimensional ℚ E] [AddCommGroup F] [Module ℚ F]
    (h : finrank ℚ E = 1) (f : E →ₗ[ℚ] F) (v : E) (hv : v ≠ 0) (hf : f v = 0) :
    f = 0 := by
  let z : LinearMap.ker f := ⟨v,hf⟩
  let : Nontrivial (LinearMap.ker f) :=
    ⟨⟨z,0,fun he => hv (congrArg Subtype.val he)⟩⟩
  have hk : 0 < finrank ℚ (LinearMap.ker f) := Module.finrank_pos
  have hr := f.finrank_range_add_finrank_ker
  have hr' : finrank ℚ (LinearMap.range f) = 0 := by omega
  let : Subsingleton (LinearMap.range f) := (Module.finrank_zero_iff (R := ℚ)).mp hr'
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (Subsingleton.elim (⟨f x,x,rfl⟩ : LinearMap.range f) 0)

theorem point_index_obstruction {X : TopCat.{0}} {a : X} {r : ℕ} {δ : TotalDual X}
    (h : pointIndex X a r δ) :
    ∃ U : Set X, IsOpen U ∧ a ∈ U ∧ ContractibleSpace U ∧
      SphereRanks (U ∩ omitPoint a : Set X) (r-1) ∧
      ((∃ z, δ r z = 1) ↔ inducedQ (overlapRight X U (omitPoint a)) (r-1) = 0) := by
  obtain ⟨n,rfl,hn,U,ho,p,rfl,hU,hr,hv,η,⟨z,hz⟩,he⟩ := h
  rw [Nat.add_sub_cancel]
  refine ⟨U,ho,p.property,hU,hr,?_⟩
  let I := TopCat.of (U ∩ omitPoint p.val : Set X)
  let : FiniteDimensional ℚ (Homology I n) := hr.1.1 n
  have hdim : finrank ℚ (Homology I n) = 1 := by
    change betti I n = 1
    rw [hr.2]
    simp [hn.ne']
  let C := mvBoundary X U (omitPoint p.val) ho hv (point_cover U p) n
  constructor
  · rintro ⟨y,hy⟩
    have hnz : C y ≠ 0 := by
      intro hzero
      have h' : η (C y) = 1 := (he y).symm.trans hy
      rw [hzero,map_zero] at h'
      exact zero_ne_one h'
    apply rank_one_killed hdim _ _ hnz
    exact ((boundary_range X U (omitPoint p.val) ho hv (point_cover U p) n (C y)).mp ⟨y,rfl⟩).2
  · intro hzero
    have hl := contractible_image_zero (overlapLeft X U (omitPoint p.val)) n z
      (positive_to_point I hn z)
    obtain ⟨y,hy⟩ := (boundary_range X U (omitPoint p.val) ho hv (point_cover U p) n z).mpr
      ⟨hl,DFunLike.congr_fun hzero z⟩
    exact ⟨y,(he y).trans ((congrArg η hy).trans hz)⟩

end KingWalterExperiment
