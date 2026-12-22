import KroneckerRWTorusAction
import KroneckerCitedGeometry
import Mathlib.Data.ZMod.Basic

/-! A closed equivariant embedding of the actual orbit quotient.
Record the King–Dimca coordinates of every translate. Semialgebraicity
is checked on stable matrices before taking the quotient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open Set TauCeti KingDimcaExperiment KroneckerPublishedModuli Topology
open KroneckerCanonicalStableOrbit KroneckerStableOrbitEuler

variable (D : Datum) (w : D.A → ℤ)
local notation "I" => RealRepresentationEntry D.source D.target D.dimension
local notation "S" => realStableLocus D.source D.target D.dimension D.weight
local notation "P" => realProject D.source D.target D.dimension D.weight

def matrixScale (z : ℂˣ) (x : I → ℝ) : I → ℝ :=
  encodeRepresentation D.source D.target D.dimension
    (scale D w z (decodeRepresentation D.source D.target D.dimension x))

theorem matrixScale_polynomial (z : ℂˣ) :
    ∃ u : I → MvPolynomial (I) ℝ, matrixScale D w z = fun x i => MvPolynomial.eval x (u i) := by
  let c := fun i : RepresentationEntry D.source D.target D.dimension =>
    RealPolynomialComplex.mul (RealPolynomialComplex.const (z.val ^ w i.1))
      (RealPolynomialComplex.coord (i,false) (i,true) : RealPolynomialComplex (I))
  refine ⟨fun i => if i.2 then (c i.1).im else (c i.1).re,?_⟩
  funext x i
  rcases i with ⟨i,b⟩
  have he : (c i).eval x = z.val ^ w i.1 * decodeComplex x i := by
    simp [c,decodeComplex]
  cases b
  · exact (congrArg Complex.re he).symm
  · exact (congrArg Complex.im he).symm

theorem matrixScale_mem (z : ℂˣ) (x : S) : matrixScale D w z x.val ∈ S := by
  let M := stableRealHomeomorph D.source D.target D.dimension D.weight x
  change KroneckerFiniteQuiverHom.Stable D.weight
    (linear D (decodeRepresentation D.source D.target D.dimension (matrixScale D w z x.val)))
  rw [matrixScale,decodeRepresentation_encodeRepresentation]
  exact scale_stable D w z M

theorem matrixScale_project (z : ℂˣ) (x : S) :
    P ⟨matrixScale D w z x.val,matrixScale_mem D w z x⟩ = act D w z (P x) := by
  change quotientMap D (stableRealHomeomorph D.source D.target D.dimension D.weight
    ⟨matrixScale D w z x.val,matrixScale_mem D w z x⟩) = quotientMap D
      (onStable D w z (stableRealHomeomorph D.source D.target D.dimension D.weight x))
  apply congrArg (quotientMap D)
  apply Subtype.ext
  exact decodeRepresentation_encodeRepresentation _ _ _ _

theorem orbit_coordinates {J : Type} [Fintype J] {f : (I → ℝ) → J → ℝ}
    (hf : IsSemialgebraicOn f S) {ι : Type} [Fintype ι] (z : ι → ℂˣ) :
    IsSemialgebraicOn (fun x (i : ι × J) => f (matrixScale D w (z i.1) x) i.2) S := by
  have hs := realStableLocus_isSemialgebraic D.source D.target D.dimension D.weight
  apply IsSemialgebraicOn.pi hs
  intro i
  have hh : IsSemialgebraicOn (f ∘ matrixScale D w (z i.1)) S := by
    have sub : S ⊆ (matrixScale D w (z i.1)) ⁻¹' S :=
      fun x hx => matrixScale_mem D w (z i.1) ⟨x,hx⟩
    obtain ⟨u,hu⟩ := matrixScale_polynomial D w (z i.1)
    rw [hu] at sub ⊢
    exact (hf.comp_eval u).mono hs sub
  simpa only [MvPolynomial.eval_X,Function.comp_apply] using
    hh.eval_comp (fun _ : Unit => MvPolynomial.X i.2)

variable {p : ℕ} [NeZero p]

theorem mod_power (q : ℂˣ) (hq : q ^ p = 1) (a b : ZMod p) :
    q ^ (a+b).val = q ^ a.val * q ^ b.val := by
  rw [← pow_add]
  rcases lt_or_ge (a.val + b.val) p with h | h
  · rw [ZMod.val_add_of_lt h]
  · rw [ZMod.val_add_val_of_le h,pow_add,hq,mul_one]

theorem cyclic_model (q : ℂˣ) (hq : q ^ p = 1) :
    ∃ J : Type, ∃ _ : Fintype J, ∃ E : canonical D → ZMod p × J → ℝ,
      IsClosedEmbedding E ∧ IsSemialgebraic (range E) ∧
      ∀ a : ZMod p, ∀ x, E (act D w (q ^ a.val) x) =
        fun i => E x (i.1+a,i.2) := by
  obtain ⟨J,tJ,e,he,_,f,hf,hfe⟩ :=
    semialgebraic_closed_embedding D.source D.target D.dimension D.weight
  let z := fun i : ZMod p => q ^ i.val
  let E := fun (x : canonical D) (i : ZMod p × J) => e (act D w (z i.1) x) i.2
  let π := fun (y : ZMod p × J → ℝ) (j : J) => y (0,j)
  have cp : Continuous π := continuous_pi fun j => continuous_apply (0,j)
  have ce : Continuous E := continuous_pi fun i =>
    (continuous_apply i.2).comp (he.continuous.comp (continuous_act D w (z i.1)))
  have eq : π ∘ E = e := by
    funext x j
    simp [π,E,z,act_one]
  have proper : IsProperMap E :=
    isProperMap_of_comp_of_t2 ce cp (eq.symm ▸ he.isProperMap)
  have inj : Function.Injective E := fun x y h =>
    he.injective ((congrFun eq x).symm.trans ((congrArg π h).trans (congrFun eq y)))
  refine ⟨J,tJ,E,.of_continuous_injective_isClosedMap ce inj proper.isClosedMap,?_,?_⟩
  · let g := fun x (i : ZMod p × J) => f (matrixScale D w (z i.1) x) i.2
    have hg (x : S) : g x.val = E (P x) := by
      funext i
      have hh := hfe ⟨matrixScale D w (z i.1) x.val,matrixScale_mem D w (z i.1) x⟩
      rw [matrixScale_project] at hh
      exact congrFun hh i.2
    have sur : Function.Surjective P :=
      (project_surjective _ _ _ _).comp
        (stableRealHomeomorph D.source D.target D.dimension D.weight).surjective
    have hr : range E = g '' (S) := by
      ext y
      constructor
      · rintro ⟨x,rfl⟩
        obtain ⟨u,rfl⟩ := sur x
        exact ⟨u.val,u.property,hg u⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨P ⟨x,hx⟩,(hg ⟨x,hx⟩).symm⟩
    rw [hr]
    exact (orbit_coordinates D w hf z).isSemialgebraic_image
  · intro a x
    funext i
    simp only [E,z,act_mul,mod_power q hq]

end TorusLocalization
