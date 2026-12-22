import KingWalterFaceDescent

/-! The constant degree-zero cocycle acts by the identity. This reduces
the normalization of the integrated diagonal to one equality of classes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

variable (X : TopCat.{0})

def unitCochain : AllCochains X :=
  fun n => Nat.casesOn (motive := fun k => Dual ℚ ((ratChains X).X k)) n
    (Sigma.desc (fun _ : simplicesQ X 0 => 𝟙 rationalCoefficients) :
      (ratChains X).X 0 ⟶ rationalCoefficients).hom (fun _ => 0)

theorem unit_vertex (σ : simplicesQ X 0) : simplexValue X (unitCochain X) σ = 1 := by
  let m : (ratChains X).X 0 ⟶ rationalCoefficients :=
    Sigma.desc (fun _ : simplicesQ X 0 => 𝟙 rationalCoefficients)
  have e : generatorQ X σ ≫ m = 𝟙 rationalCoefficients := by
    unfold generatorQ SSet.ιChainComplex m
    rw [Sigma.ι_comp_desc]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (1 : ℚ)

theorem unit_closed : cobQ X (unitCochain X) = 0 := by
  apply simplex_extQ
  intro n σ
  match n with
  | 0 => rfl
  | 1 =>
    rw [simplex_cobQ]
    simp [Fin.sum_univ_two,unit_vertex,show simplexValue X 0 σ = 0 from rfl]
  | n+2 => rfl

theorem unit_face (d : AllCochains X) : faceProduct X (unitCochain X) d = d := by
  apply simplex_extQ
  intro n σ
  rw [simplex_faceProduct]
  unfold faceValue
  rw [Fin.sum_univ_succ]
  have he : backFace (0 : Fin (n+1)) = 𝟙 ⦋n⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    apply Fin.ext
    exact Nat.zero_add j.val
  have ht (i : Fin n) (τ : simplicesQ X i.succ.val) :
      simplexValue X (unitCochain X) τ = 0 := rfl
  simp only [ht, zero_mul, Finset.sum_const_zero, add_zero]
  change simplexValue X (unitCochain X)
    ((TopCat.toSSet.obj X).map (frontFace (0 : Fin (n+1))).op σ) *
    simplexValue X d ((TopCat.toSSet.obj X).map (backFace (0 : Fin (n+1))).op σ) = _
  have hb : (TopCat.toSSet.obj X).map (backFace (0 : Fin (n+1))).op σ = σ := by
    have aux (f : ⦋n⦌ ⟶ ⦋n⦌) (hf : f = 𝟙 ⦋n⦌) :
        (TopCat.toSSet.obj X).map f.op σ = σ := by
      rw [hf,op_id,CategoryTheory.Functor.map_id]
      rfl
    exact aux _ he
  exact (congrArg₂ (· * ·)
    (unit_vertex X ((TopCat.toSSet.obj X).map (frontFace (0 : Fin (n+1))).op σ))
    (congrArg (fun τ : simplicesQ X n => simplexValue X d τ) hb)).trans (one_mul _)

def singularUnit : TotalDual X := (closed_represents (unit_closed X)).choose

theorem singularUnit_mul (a : TotalDual X) : singularCup X (singularUnit X) a = a := by
  obtain ⟨d,hd⟩ := singular_cochain_exists X a
  have h := cup_represents (closed_represents (unit_closed X)).choose_spec hd
  rw [unit_face] at h
  exact represents_unique h hd

end KingWalterExperiment
