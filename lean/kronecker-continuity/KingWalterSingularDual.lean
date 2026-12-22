import KingWalterEuler
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Degreewise rational duals of the singular homology used by the Euler characteristic. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology KroneckerOrdinarySingularEuler Module

abbrev TotalDual (X : TopCat.{0}) := ∀ n : ℕ, Module.Dual ℚ (Homology X n)

def evenDual (X : TopCat.{0}) : Submodule ℚ (TotalDual X) where
  carrier := {u | ∀ n, Odd n → u n = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro u v hu hv n hn
    rw [Pi.add_apply, hu n hn, hv n hn, add_zero]
  smul_mem' := by
    intro c u hu n hn
    rw [Pi.smul_apply, hu n hn, smul_zero]

def pullDual {X Y : TopCat.{0}} (f : X ⟶ Y) : TotalDual Y →ₗ[ℚ] TotalDual X where
  toFun u n := (u n).comp
    ((((singularHomologyFunctor (ModuleCat ℚ) n).obj (ModuleCat.of ℚ ℚ)).map f).hom)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullDual_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (u : TotalDual Z) :
    pullDual (f ≫ g) u = pullDual f (pullDual g u) := by
  funext n
  apply LinearMap.ext
  intro v
  simp [pullDual]

theorem pullDual_id (X : TopCat.{0}) (u : TotalDual X) : pullDual (𝟙 X) u = u := by
  funext n
  apply LinearMap.ext
  intro v
  simp [pullDual]

theorem pullDual_even {X Y : TopCat.{0}} (f : X ⟶ Y) {u : TotalDual Y}
    (hu : u ∈ evenDual Y) : pullDual f u ∈ evenDual X := by
  intro n hn
  apply LinearMap.ext
  intro v
  simp [pullDual, hu n hn]

abbrev squareSpace (X : TopCat.{0}) := TopCat.of (X × X)

def firstMap (X : TopCat.{0}) : squareSpace X ⟶ X :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

def secondMap (X : TopCat.{0}) : squareSpace X ⟶ X :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

def diagonalMap (X : TopCat.{0}) : X ⟶ squareSpace X :=
  TopCat.ofHom ⟨fun x => (x,x), continuous_id.prodMk continuous_id⟩

theorem diagonal_pullbacks (X : TopCat.{0}) (a : TotalDual X) :
    pullDual (diagonalMap X) (pullDual (firstMap X) a) = a ∧
    pullDual (diagonalMap X) (pullDual (secondMap X) a) = a := by
  rw [← pullDual_comp, ← pullDual_comp, show diagonalMap X ≫ firstMap X = 𝟙 X from rfl,
    show diagonalMap X ≫ secondMap X = 𝟙 X from rfl, pullDual_id]
  exact ⟨rfl,rfl⟩

theorem evenDual_iff (X : TopCat.{0}) (hX : Admissible X) :
    evenDual X = ⊤ ↔ ∀ n, Odd n → betti X n = 0 := by
  classical
  constructor
  · intro h n hn
    have hv (v : Homology X n) : v = 0 := by
      by_contra hne
      obtain ⟨f,hf⟩ := Projective.exists_dual_ne_zero ℚ hne
      let u : TotalDual X := Pi.single n f
      have hu : u ∈ evenDual X := by rw [h]; exact Submodule.mem_top
      have he : u n = 0 := hu n hn
      have hu' : f = 0 := by simpa [u] using he
      exact hf (by rw [hu']; rfl)
    let : Subsingleton (Homology X n) := ⟨fun v w => (hv v).trans (hv w).symm⟩
    exact Module.finrank_zero_of_subsingleton
  · intro h
    apply top_unique
    intro u _ n hn
    let : FiniteDimensional ℚ (Homology X n) := hX.1 n
    let : Subsingleton (Homology X n) := (Module.finrank_zero_iff (R := ℚ)).mp (h n hn)
    apply LinearMap.ext
    intro v
    rw [Subsingleton.elim v 0, map_zero, map_zero]

end KingWalterExperiment
