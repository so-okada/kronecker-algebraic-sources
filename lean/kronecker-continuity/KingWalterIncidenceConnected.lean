import KingWalterIncidenceIntegration
import KingWalterComplexPath
import Mathlib.Algebra.Polynomial.Roots

/-! Connectedness of the Grassmannian parameter base and constancy of
the slice evaluations. Between spanning column tuples the nonspanning
parameters of a complex affine line form a finite set. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open KroneckerScopedModuli KroneckerAllMPublishedDatum KroneckerFiniteQuiverHom
open KroneckerApplicationScope KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open scoped Matrix unitInterval

variable {m b : ℕ}

def columnLine (z w : Columns m b) (t : ℂ) : Columns m b := z + t • (w-z)

def columnMinorPolynomial (J : Pivot m b) (z w : Columns m b) : Polynomial ℂ :=
  (Matrix.of (fun i j : Fin b => Polynomial.C (z (pivot J j) i) +
    Polynomial.X * Polynomial.C (w (pivot J j) i - z (pivot J j) i))).det

theorem columnMinorPolynomial_eval (J : Pivot m b) (z w : Columns m b) (t : ℂ) :
    (columnMinorPolynomial J z w).eval t = (pivotMinor J (columnLine z w t)).det := by
  unfold columnMinorPolynomial
  change (Polynomial.evalRingHom t) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change Polynomial.eval t (Polynomial.C (z (pivot J j) i) +
    Polynomial.X * Polynomial.C (w (pivot J j) i - z (pivot J j) i)) =
      z (pivot J j) i + t * (w (pivot J j) i - z (pivot J j) i)
  simp

theorem columnLine_bad_finite (z w : FullColumns m b) :
    {t : ℂ | Submodule.span ℂ (Set.range (columnLine z.val w.val t)) ≠ ⊤}.Finite := by
  obtain ⟨J,hJ⟩ := full_has_pivot z
  have hp : columnMinorPolynomial J z.val w.val ≠ 0 := by
    intro h
    have hz := columnMinorPolynomial_eval J z.val w.val 0
    rw [h,Polynomial.eval_zero,show columnLine z.val w.val 0 = z.val by simp [columnLine]] at hz
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hJ)) hz.symm
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  intro t ht
  change (columnMinorPolynomial J z.val w.val).eval t = 0
  rw [columnMinorPolynomial_eval]
  by_contra h
  exact ht (pivot_full J ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)))

theorem fullColumns_joined (z w : FullColumns m b) : Joined z w := by
  let S := {t : ℂ | Submodule.span ℂ (Set.range (columnLine z.val w.val t)) ≠ ⊤}
  have hd : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hp := Set.Countable.isPathConnected_compl_of_one_lt_rank hd (columnLine_bad_finite z w).countable
  have hline₀ : columnLine z.val w.val 0 = z.val := by simp [columnLine]
  have hline₁ : columnLine z.val w.val 1 = w.val := by
    rw [columnLine,one_smul,add_comm,sub_add_cancel]
  have h₀ : (0 : ℂ) ∈ Sᶜ := by
    change ¬ Submodule.span ℂ (Set.range (columnLine z.val w.val 0)) ≠ ⊤
    exact fun h => h ((congrArg (fun u : Columns m b => Submodule.span ℂ (Set.range u)) hline₀).trans z.property)
  have h₁ : (1 : ℂ) ∈ Sᶜ := by
    change ¬ Submodule.span ℂ (Set.range (columnLine z.val w.val 1)) ≠ ⊤
    exact fun h => h ((congrArg (fun u : Columns m b => Submodule.span ℂ (Set.range u)) hline₁).trans w.property)
  obtain ⟨γ,hγ⟩ := hp.joinedIn _ h₀ _ h₁
  have hf (t : I) : Submodule.span ℂ (Set.range (columnLine z.val w.val (γ t))) = ⊤ := by
    by_contra h
    exact hγ t h
  refine ⟨{ toFun := fun t => ⟨columnLine z.val w.val (γ t),hf t⟩
            continuous_toFun := (continuous_const.add
              (γ.continuous.smul continuous_const)).subtype_mk _
            source' := ?_
            target' := ?_ }⟩
  · apply Subtype.ext
    change columnLine z.val w.val (γ 0) = z.val
    rw [γ.source,hline₀]
  · apply Subtype.ext
    change columnLine z.val w.val (γ 1) = w.val
    rw [γ.target,hline₁]

theorem grassmann_pathConnected (G : Geometry) (m b : ℕ)
    (h : Nonempty (G.space (datum m 1 b))) : PathConnectedSpace (G.space (datum m 1 b)) := by
  have hn : Nonempty (FullColumns m b) := by
    obtain ⟨x⟩ := h
    obtain ⟨z,_⟩ := (columnProject_quotient G m b).surjective x
    exact ⟨z⟩
  let : PathConnectedSpace (FullColumns m b) := ⟨hn,fullColumns_joined⟩
  exact (columnProject_quotient G m b).surjective.pathConnectedSpace
    (columnProject_quotient G m b).continuous

theorem vertexBase_pathConnected (D : Datum) (b : ℕ) (h : Nonempty (vertexBase D b)) :
    PathConnectedSpace (vertexBase D b) := by
  obtain ⟨x⟩ := h
  let : ∀ v : D.V, PathConnectedSpace
      (actualGeometry.space (datum (b * D.dimension v) 1 (D.dimension v))) :=
    fun v => grassmann_pathConnected actualGeometry (b * D.dimension v) (D.dimension v) ⟨x v⟩
  exact (inferInstance : PathConnectedSpace (vertexProduct D b))

theorem incidence_slice_homotopic {Y B : TopCat.{0}} [PathConnectedSpace B] (g : Y ⟶ B)
    (T : Type) [TopologicalSpace T] (x y : Y) :
    (sliceInclusion Y T x ≫ incidenceClassifier g T).hom.Homotopic
      (sliceInclusion Y T y ≫ incidenceClassifier g T).hom := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined (g x) (g y)
  refine ⟨{ toFun := fun p => ((γ p.1,p.2.1),p.2.2)
            continuous_toFun := ((γ.continuous.comp continuous_fst).prodMk
              continuous_snd.fst).prodMk continuous_snd.snd
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro p
    change ((γ 0,p.1),p.2) = ((g x,p.1),p.2)
    rw [γ.source]
  · intro p
    change ((γ 1,p.1),p.2) = ((g y,p.1),p.2)
    rw [γ.target]

theorem incidence_slice_constant {Y B : TopCat.{0}} [PathConnectedSpace B] (g : Y ⟶ B)
    (T : Type) [TopologicalSpace T] (w : TotalDual (TopCat.of ((B × Y) × T)))
    (x y : Y) :
    pullDual (sliceInclusion Y T x) (pullDual (incidenceClassifier g T) w) =
      pullDual (sliceInclusion Y T y) (pullDual (incidenceClassifier g T) w) := by
  rw [← pullDual_comp,← pullDual_comp]
  funext n
  apply LinearMap.ext
  intro z
  exact congrArg (w n) (DFunLike.congr_fun
    (inducedQ_homotopic _ _ (incidence_slice_homotopic g T x y) n) z)

theorem positive_of_single_point_cycle (G : Geometry) (D : Datum) [Covered D]
    (ha : Acyclic D) (hz : Nonzero D) (hb : Balanced D) (hi : Indivisible D)
    (hne : Nonempty (G.space D))
    (hglobal : ∀ (n : ℕ) (x : canonical D)
      (p : Projectivization ℂ (Fin n → VertexSpace D))
      (c : TotalDual (TopCat.of (canonical D × Projectivization ℂ (Fin n → VertexSpace D)))),
      let r := 2 * (modelDimension D + (finrank ℂ (Fin n → VertexSpace D) - 1))
      pointIndex _ (x,p) r c → ∃ z, c r z = 1) :
    1 ≤ G.euler D := by
  by_cases hd : 0 < modelDimension D
  · have hneY : Nonempty (canonical D) := hne.map (G.comparison D).symm
    let x := Classical.choice hneY
    obtain ⟨b,g,hB,n,u,w,hw,_,hc,hpoints⟩ := incidence_slices D ha hz hb hi hd hneY
    let Y := canonical D
    let T := Projectivization ℂ (Fin n → VertexSpace D)
    let r := 2 * (modelDimension D + (finrank ℂ (Fin n → VertexSpace D) - 1))
    let : PathConnectedSpace (vertexBase D b) := vertexBase_pathConnected D b ⟨g x⟩
    obtain ⟨z,hz'⟩ := hglobal n x (u x) _ (hpoints x)
    have hf (y : Y) :
        pullDual (sliceInclusion Y T y) (pullDual (incidenceClassifier g T) w) r z = 1 := by
      rw [incidence_slice_constant g T w y x]
      exact hz'
    have hr : Even r := ⟨modelDimension D + (finrank ℂ (Fin n → VertexSpace D) - 1),
      by dsimp [r]; omega⟩
    exact positive_of_odd_vanishing G D hne
      (incidence_odd_vanishing g T r hr (canonical_finite D) hB w hw z hf hc)
  · have hr : (∑ a, D.dimension (D.source a) * D.dimension (D.target a)) <
        ∑ v, D.dimension v * D.dimension v := by
      unfold modelDimension at hd
      omega
    rw [rigid_euler_one G D hne hr]

end KingWalterExperiment
