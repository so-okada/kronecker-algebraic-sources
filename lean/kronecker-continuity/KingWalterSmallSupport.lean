import KingWalterSingularSupports

/-! A cochain supported away from each member of an open cover evaluates
to zero on every homology class by the King–Dimca small-chain isomorphism. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open CategoryTheory Module AlgebraicTopology KroneckerOrdinarySingularEuler
open DifferentialGeometry.Homology KingDimcaExperiment

open scoped Simplicial

theorem small_support_zero (X : TopCat.{0}) {ι : Type} (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hu : ∀ x : X, ∃ i, x ∈ U i)
    (n : ℕ) (a : Dual ℚ (Homology X n)) (c : Dual ℚ ((ratChains X).X n))
    (hc : RepresentsDual ((ratChains X).sc n) a c)
    (h : ∀ i, avoids X n c (U i)) : a = 0 := by
  let φ := smallChainMap X U rationalCoefficients
  let ψ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).map φ
  let e := smallChainHomologyIso X U rationalCoefficients ho hu n
  have hs : Function.Surjective (ShortComplex.homologyMap ψ) :=
    e.toLinearEquiv.surjective
  apply dual_zero_of_chain_cover ψ hs a c hc
  let C : (ratChains X).X n ⟶ ModuleCat.of ℚ ℚ := ModuleCat.ofHom c
  have he : φ.f n ≫ C = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    obtain ⟨i,hi⟩ := σ.property
    let V := fun _ : Unit => U i
    let τ : (smallSingularSimplices X V : SSet) _⦋n⦌ := ⟨σ.val,(),hi⟩
    have hz : (smallChainMap X V rationalCoefficients).f n ≫ C = 0 := by
      ext x
      exact h i x
    unfold φ
    erw [← Category.assoc,ι_smallChainMap_f,Limits.comp_zero]
    change (TopCat.toSSet.obj X).ιChainComplex τ.val ≫ C = 0
    erw [← ι_smallChainMap_f X V rationalCoefficients τ,Category.assoc,hz,Limits.comp_zero]
  intro x
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x

theorem two_support_zero (X : TopCat.{0}) (U V : Set X)
    (ho : IsOpen U) (hv : IsOpen V) (hu : ∀ x : X, x ∈ U ∨ x ∈ V)
    (n : ℕ) (a : Dual ℚ (Homology X n)) (c : Dual ℚ ((ratChains X).X n))
    (hc : RepresentsDual ((ratChains X).sc n) a c) (h : avoids X n c U)
    (h' : avoids X n c V) : a = 0 := by
  apply small_support_zero X (fun b : Bool => if b then U else V) _ _ n a c hc
  · intro b
    cases b
    · exact h'
    · exact h
  · intro b
    cases b
    · exact hv
    · exact ho
  · intro x
    rcases hu x with hx | hx
    · exact ⟨true,hx⟩
    · exact ⟨false,hx⟩

end KingWalterExperiment
