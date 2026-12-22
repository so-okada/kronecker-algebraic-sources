import KingWalterBundleLink
import KingWalterPointBoundary

/-! Compute the top-degree evaluation through a normalized generator
on a punctured chart, for the actual bundle unit link. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open Topology

def pointIndex (X : TopCat.{0}) (a : X) (r : ℕ) (δ : TotalDual X) : Prop :=
  ∃ n : ℕ, r = n + 1 ∧ 0 < n ∧
  ∃ U : Set X, ∃ ho : IsOpen U, ∃ p : U, p.val = a ∧ ContractibleSpace U ∧
    SphereRanks (U ∩ omitPoint p.val : Set X) n ∧
    ∃ hv : IsOpen (omitPoint p.val),
    ∃ η : Dual ℚ (Homology (TopCat.of (U ∩ omitPoint p.val : Set X)) n),
      (∃ z, η z = 1) ∧
      ∀ y, δ (n+1) y = η (mvBoundary X U (omitPoint p.val) ho hv (point_cover U p) n y)

variable {Z V ι : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

theorem bundle_point_index [FiniteDimensional ℂ V] {X : TopCat.{0}} [T2Space X] [CompactSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (q : X ⟶ TopCat.of Z) (s : X → V) (a : X)
    (hs : Continuous (fun x => (⟨q x,s x⟩ : A.TotalSpace)))
    (hz : ∀ x, s x = 0 → x = a) (hl : bundleUnitLink E A q s a)
    (hp : 0 < finrank ℝ V) (c : TotalDual (poleSpace A))
    (hd : ∃ z, c (finrank ℝ V) (inducedQ (poleAt A (q a)) (finrank ℝ V) z) = 1)
    (hzero : pullDual (poleMap A (-1) (neg_ne_zero.mpr one_ne_zero)) c = 0) :
    pointIndex X a (finrank ℝ V) (pullDual q (pullDual (poleMap A 1 one_ne_zero) c)) := by
  obtain ⟨_,_,d,h₀,b,ho,hb,t,ht,i,m,_,hm,_,hu⟩ := hl
  let B := Metric.ball (0 : E) d
  let o : B := ⟨0,Metric.mem_ball_self h₀⟩
  let U := Set.range b
  let e : B ≃ₜ U := ho.isEmbedding.toHomeomorph
  let p := e o
  have ha : p.val = a := hb
  have hdim : finrank ℝ E = finrank ℝ V := by
    rw [finrank_real_of_complex,finrank_real_of_complex,(t o).finrank_eq]
  let n := finrank ℝ E - 1
  have hn : 0 < n := by
    have h := finrank_real_of_complex E
    dsimp [n]
    omega
  have hnv : finrank ℝ V = n+1 := by dsimp [n]; omega
  have hc : ContractibleSpace B := (convex_ball _ _).contractibleSpace ⟨0,Metric.mem_ball_self h₀⟩
  let : ContractibleSpace U := e.contractibleSpace_iff.mp hc
  have he (x : U) : b (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  have hj (x : U) : x.val ∈ omitPoint p.val ↔ (e.symm x).val ≠ 0 := by
    constructor
    · intro h h'
      have hx : e.symm x = o := Subtype.ext h'
      exact h ((he x).symm.trans (congrArg b hx))
    · intro h h'
      have hx : x = p := Subtype.ext h'
      apply h
      rw [hx]
      exact congrArg Subtype.val (e.symm_apply_apply o)
  let I := (U ∩ omitPoint p.val : Set X)
  let j : I ≃ₜ linkDomain E d :=
    restrictIntersection (B := omitPoint p.val) (D := {v : E | v ≠ 0}) e.symm hj
  have hr : SphereRanks I n := by
    have h := punctured_convex_ranks B (convex_ball _ _) Metric.isOpen_ball (Metric.mem_ball_self h₀)
    rw [hdim,hnv] at h
    exact sphereRanks_homeo j h
  let T := fun x : U => t (e.symm x)
  have hT (v : E) : Continuous (fun x : U => (⟨q x.val,T x v⟩ : A.TotalSpace)) := by
    apply ((ht v).comp e.symm.continuous).congr
    intro x
    exact congrArg (fun y : X => (⟨q y,T x v⟩ : A.TotalSpace)) (he x)
  let k : TopCat.of I ⟶ TopCat.of (nonzeroVectors E) :=
    TopCat.ofHom ⟨fun x => m (j x),m.continuous.comp j.continuous⟩
  have hk (x : I) : (k x).val = (T (overlapLeft X U (omitPoint p.val) x)).symm (s x.val) := by
    let y : U := ⟨x.val,x.property.1⟩
    have hx : s (b (e.symm y)) = T y (k x).val := hm (j x)
    rw [he] at hx
    apply (T y).injective
    exact hx.symm.trans ((T y).apply_symm_apply (s x.val)).symm
  rw [hnv,← ha] at hd
  obtain ⟨ν,hν,heval⟩ := point_evaluation A q s hs U T hT ho.isOpen_range p
    (fun x h => (hz x h).trans ha.symm) k hk n (c (n+1)) hd
  let η := ν.comp (inducedQ k n)
  refine ⟨n,hnv,hn,U,ho.isOpen_range,p,ha,inferInstance,hr,omitPoint_open _,η,?_,?_⟩
  · obtain ⟨z,_,hpair⟩ := hu ν hν
    let l : TopCat.of (linkDomain E d) ⟶ TopCat.of I :=
      TopCat.ofHom ⟨j.symm,j.symm.continuous⟩
    have hcomp : l ≫ k = TopCat.ofHom m := by
      apply TopCat.ext
      intro x
      exact congrArg m (j.apply_symm_apply x)
    refine ⟨inducedQ l n z,?_⟩
    unfold η
    rw [LinearMap.comp_apply,inducedQ_comp,hcomp]
    exact hpair
  · intro y
    have h := heval y
    have hsouth : c (n+1) (inducedQ (q ≫ poleMap A (-1) (neg_ne_zero.mpr one_ne_zero)) (n+1) y) = 0 := by
      have hh := congrArg (pullDual q) hzero
      rw [← pullDual_comp,map_zero] at hh
      exact DFunLike.congr_fun (congrFun hh (n+1)) y
    rw [hsouth,sub_zero] at h
    rw [← pullDual_comp]
    exact h

end KingWalterExperiment
