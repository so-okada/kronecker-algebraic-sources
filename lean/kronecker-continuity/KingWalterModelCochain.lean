import KingWalterPointObstruction
import KingWalterSlantVertex
import KingWalterCupGrading

/-! On a contractible model every closed total cochain differs
from a scalar multiple of the unit by a coboundary. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler Module
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

variable {A B C : TopCat.{0}}

def differentialQ (Y : TopCat.{0}) : AllCochains Y →ₗ[ℚ] AllCochains Y where
  toFun := cobQ Y
  map_add' := by
    intro c d
    funext k
    cases k with
    | zero => exact (zero_add _).symm
    | succ k => rfl
  map_smul' := by
    intro r c
    funext k
    cases k with
    | zero => exact (smul_zero r).symm
    | succ k => rfl

def pullC (f : A ⟶ B) : AllCochains B →ₗ[ℚ] AllCochains A where
  toFun := cochainPull f
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem pullC_comp (f : A ⟶ B) (g : B ⟶ C) (c : AllCochains C) :
    pullC f (pullC g c) = pullC (f ≫ g) c := by
  apply simplex_extQ
  intro k σ
  change simplexValue A (cochainPull f (cochainPull g c)) σ =
    simplexValue A (cochainPull (f ≫ g) c) σ
  rw [simplex_pull,simplex_pull,simplex_pull,TopCat.toSSet.map_comp]
  rfl

theorem pullC_d (f : A ⟶ B) (c : AllCochains B) :
    pullC f (differentialQ B c) = differentialQ A (pullC f c) := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    apply LinearMap.ext
    intro v
    exact congrArg (c k) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((chainQ f).comm (k+1) k)) v)

theorem differentialQ_twice (c : AllCochains A) :
    differentialQ A (differentialQ A c) = 0 := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      apply LinearMap.ext
      intro x
      have h : (ratChains A).d (k+1) k ((ratChains A).d (k+2) (k+1) x) = 0 :=
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
          ((ratChains A).d_comp_d (k+2) (k+1) k)) x
      exact (congrArg (c k) h).trans (map_zero _)

theorem pullC_unit (f : A ⟶ B) : pullC f (unitCochain B) = unitCochain A := by
  apply simplex_extQ
  intro k σ
  cases k with
  | zero =>
    change simplexValue A (cochainPull f (unitCochain B)) σ = _
    rw [simplex_pull,unit_vertex,unit_vertex]
  | succ k => rfl

theorem model_closed [ContractibleSpace A] (c : AllCochains A)
    (hc : differentialQ A c = 0) :
    ∃ r : ℚ, ∃ e : AllCochains A, differentialQ A e = c - r • unitCochain A := by
  obtain ⟨a,ha⟩ := closed_represents hc
  let p := Classical.choice (inferInstance : Nonempty A)
  let f : A ⟶ A := TopCat.ofHom (ContinuousMap.const A p)
  have hf : pullDual f a = a := by
    funext k
    apply LinearMap.ext
    intro x
    have h := inducedQ_homotopic f (𝟙 A) (maps_to_contractible _ _) k
    exact congrArg (a k) ((DFunLike.congr_fun h x).trans (inducedQ_id A k x))
  let τ : simplicesQ A 0 := (A.toSSetObjEquiv _).symm (ContinuousMap.const _ p)
  let r := vertexEval a τ
  have he : a = r • singularUnit A := by
    funext k
    cases k with
    | zero =>
      apply vertexEval_ext
      intro σ
      rw [vertexEval_smul,vertexEval_unit,mul_one]
      have h := vertexEval_natural f a σ
      rw [hf] at h
      exact h
    | succ k =>
      apply LinearMap.ext
      intro x
      have hx : x = 0 := (inducedQ_id A (k+1) x).symm.trans
        (contractible_image_zero (𝟙 A) (k+1) x (positive_to_point A (Nat.succ_pos k) x))
      rw [hx,map_zero,map_zero]
  rw [he] at ha
  exact ⟨r,(represents_iff_cob (represents_smul r
    (closed_represents (unit_closed A)).choose_spec)).mp ha⟩

end KingWalterExperiment
