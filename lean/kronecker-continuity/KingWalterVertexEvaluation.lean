import KingWalterFaceNatural
import KingWalterFaceUnit

/-! Vertex evaluation of degree-zero singular classes. Evaluation is independent
of all cochain choices and detects degree-zero equality. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment
open CategoryTheory.Limits Opposite Simplicial

variable {X Y : TopCat.{0}}

theorem represents_zero_degree {c d : AllCochains X} {a : TotalDual X}
    (hc : RepresentsAll X c a) (hd : RepresentsAll X d a) : c 0 = d 0 := by
  obtain ⟨e,he⟩ := (represents_iff_cob hd).mp hc
  have h : (0 : Dual ℚ ((ratChains X).X 0)) = c 0 - d 0 := congrFun he 0
  exact sub_eq_zero.mp h.symm

def vertexEval (a : TotalDual X) (σ : simplicesQ X 0) : ℚ :=
  simplexValue X (singular_cochain_exists X a).choose σ

theorem vertexEval_represents {c : AllCochains X} {a : TotalDual X}
    (hc : RepresentsAll X c a) (σ : simplicesQ X 0) :
    vertexEval a σ = simplexValue X c σ := by
  unfold vertexEval simplexValue
  rw [represents_zero_degree (singular_cochain_exists X a).choose_spec hc]

theorem vertexEval_add (a b : TotalDual X) (σ : simplicesQ X 0) :
    vertexEval (a+b) σ = vertexEval a σ + vertexEval b σ := by
  obtain ⟨c,hc⟩ := singular_cochain_exists X a
  obtain ⟨d,hd⟩ := singular_cochain_exists X b
  rw [vertexEval_represents (represents_add hc hd), vertexEval_represents hc,
    vertexEval_represents hd]
  rfl

theorem vertexEval_smul (r : ℚ) (a : TotalDual X) (σ : simplicesQ X 0) :
    vertexEval (r • a) σ = r * vertexEval a σ := by
  obtain ⟨c,hc⟩ := singular_cochain_exists X a
  rw [vertexEval_represents (represents_smul r hc), vertexEval_represents hc]
  rfl

theorem vertexEval_natural (q : X ⟶ Y) (a : TotalDual Y) (σ : simplicesQ X 0) :
    vertexEval (pullDual q a) σ = vertexEval a ((TopCat.toSSet.map q).app _ σ) := by
  obtain ⟨c,hc⟩ := singular_cochain_exists Y a
  rw [vertexEval_represents (pull_represents q hc), simplex_pull, vertexEval_represents hc]

theorem vertexEval_unit (σ : simplicesQ X 0) :
    vertexEval (singularUnit X) σ = 1 := by
  unfold singularUnit
  rw [vertexEval_represents (closed_represents (unit_closed X)).choose_spec, unit_vertex]

theorem vertexEval_mul (a b : TotalDual X) (σ : simplicesQ X 0) :
    vertexEval (singularCup X a b) σ = vertexEval a σ * vertexEval b σ := by
  obtain ⟨c,hc⟩ := singular_cochain_exists X a
  obtain ⟨d,hd⟩ := singular_cochain_exists X b
  change vertexEval (cupValue a b) σ = vertexEval a σ * vertexEval b σ
  rw [vertexEval_represents (cup_represents hc hd), simplex_faceProduct,
    vertexEval_represents hc, vertexEval_represents hd]
  have hf : frontFace (0 : Fin 1) = 𝟙 ⦋0⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    apply Fin.ext
    rfl
  have hb : backFace (0 : Fin 1) = 𝟙 ⦋0⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    apply Fin.ext
    exact Nat.zero_add j.val
  simp [faceValue, hf, hb, op_id, CategoryTheory.Functor.map_id]

theorem vertexEval_ext (a b : TotalDual X)
    (h : ∀ σ : simplicesQ X 0, vertexEval a σ = vertexEval b σ) : a 0 = b 0 := by
  obtain ⟨c,hc⟩ := singular_cochain_exists X a
  obtain ⟨d,hd⟩ := singular_cochain_exists X b
  have he : c 0 = d 0 := by
    suffices e : (ModuleCat.ofHom (c 0) : (ratChains X).X 0 ⟶ rationalCoefficients) =
        ModuleCat.ofHom (d 0) from congrArg ModuleCat.Hom.hom e
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hv := h σ
    rw [vertexEval_represents hc, vertexEval_represents hd] at hv
    change c 0 (generatorQ X σ x) = d 0 (generatorQ X σ x)
    have aux (f : ℚ →ₗ[ℚ] ℚ) (t : ℚ) : f t = t * f 1 := by
      simpa only [smul_eq_mul, mul_one] using f.map_smul t (1 : ℚ)
    exact (aux ((c 0).comp (generatorQ X σ).hom) x).trans
      ((congrArg (fun t : ℚ => x * t) hv).trans
        (aux ((d 0).comp (generatorQ X σ).hom) x).symm)
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((ratChains X).sc 0).homologyπ).mp
    inferInstance v
  exact (hc 0 z).symm.trans ((DFunLike.congr_fun he _).trans (hd 0 z))

theorem singularUnit_positive_degree (n : ℕ) (hn : 0 < n) : singularUnit X n = 0 := by
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((ratChains X).sc n).homologyπ).mp
    inferInstance v
  have h := (closed_represents (unit_closed X)).choose_spec n z
  cases n with
  | zero => omega
  | succ n => exact h.symm

theorem eq_unit_of_vertices (a : TotalDual X)
    (hz : ∀ n, 0 < n → a n = 0)
    (hv : ∀ σ : simplicesQ X 0, vertexEval a σ = 1) : a = singularUnit X := by
  funext n
  cases n with
  | zero => exact vertexEval_ext a (singularUnit X) (fun σ => (hv σ).trans (vertexEval_unit σ).symm)
  | succ n => rw [hz _ (Nat.succ_pos _), singularUnit_positive_degree _ (Nat.succ_pos _)]

end KingWalterExperiment
