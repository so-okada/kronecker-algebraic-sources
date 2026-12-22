import KingWalterModelCochain

/-! Cochain identities for the slant product and the right cup unit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler Module
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

theorem face_unit_right (A : TopCat.{0}) (c : AllCochains A) :
    faceProduct A c (unitCochain A) = c := by
  apply simplex_extQ
  intro k σ
  rw [simplex_faceProduct]
  unfold faceValue
  rw [Finset.sum_eq_single (Fin.last k)]
  · have h (i : ℕ) (e : i = 0) (τ : simplicesQ A i) :
        simplexValue A (unitCochain A) τ = 1 := by
      subst i
      exact unit_vertex A τ
    rw [h _ (Nat.sub_self k),mul_one]
    have he : frontFace (Fin.last k) = 𝟙 ⦋k⦌ := by
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      rfl
    have aux (f : ⦋k⦌ ⟶ ⦋k⦌) (hf : f = 𝟙 ⦋k⦌) :
        (TopCat.toSSet.obj A).map f.op σ = σ := by
      rw [hf,op_id,CategoryTheory.Functor.map_id]
      rfl
    exact congrArg (fun τ : simplicesQ A k => simplexValue A c τ) (aux _ he)
  · intro i _ hi
    have h (j : ℕ) (hj : 0 < j) (τ : simplicesQ A j) :
        simplexValue A (unitCochain A) τ = 0 := by
      cases j with
      | zero => omega
      | succ j => rfl
    have hlt : i.val ≠ k := fun e => hi (Fin.ext e)
    rw [h (k-i.val) (by omega),mul_zero]
  · simp

variable (X : TopCat.{0}) (n : ℕ) (z : (ratChains X).X n) (hz : ((ratChains X).sc n).g z = 0)

def slantL (A : TopCat.{0}) : AllCochains (TopCat.of (A × X)) →ₗ[ℚ] AllCochains A where
  toFun := slantCochain X n z hz A
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem slantL_natural {A B : TopCat.{0}} (f : A ⟶ B) (c : AllCochains (TopCat.of (B × X))) :
    pullC f (slantL X n z hz B c) =
      slantL X n z hz A (pullC ((appendSpace X).map f) c) := by
  funext k
  apply LinearMap.ext
  intro v
  exact congrArg (c (n+k)) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (fixedCycleProductChosen_natural X n z hz A B f k)) v)

theorem slantL_d (A : TopCat.{0}) (c : AllCochains (TopCat.of (A × X))) :
    slantL X n z hz A (differentialQ _ c) = differentialQ A (slantL X n z hz A c) := by
  funext k
  apply LinearMap.ext
  intro v
  cases k with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      let D := ratChains (TopCat.of (A × X))
      have h := fixedCycleProductChosen_zero_cycle X (n+1) z hz A
      change fixedCycleProductChosen X (n+1) z hz A 0 ≫
        D.d (n+1) ((ComplexShape.down ℕ).next (n+1)) = 0 at h
      rw [ChainComplex.next_nat_succ] at h
      have he : D.d (n+1) n (fixedCycleProductChosen X (n+1) z hz A 0 v) = 0 :=
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) v
      exact (congrArg (c n) he).trans (map_zero _)
  | succ k =>
    exact congrArg (c (n+k)) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (fixedCycleProductChosen_boundary X n z hz A k)) v)

end KingWalterExperiment
