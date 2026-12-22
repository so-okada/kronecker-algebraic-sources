import KingWalterMVLocal

/-! The difference on a global cycle lifts to local homology.
Its connecting image is the common map applied to the original boundary. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

theorem lift_variation {K L M : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    {P Q : ShortComplex (ChainComplex (ModuleCat.{0} ℚ) ℕ)}
    (φ : P ⟶ Q) (hP : P.ShortExact) (hQ : Q.ShortExact)
    (i : P.X₃ ⟶ K) (j : Q.X₃ ⟶ L) (u : P.X₁ ⟶ Q.X₁) (v w : K ⟶ M) (m : L ⟶ M)
    (h₁ : φ.τ₁ = u) (h₃ : φ.τ₃ ≫ j ≫ m = i ≫ (v - w))
    (n : ℕ) (d : K.homology (n+1) ⟶ P.X₁.homology n)
    (e : L.homology (n+1) ⟶ Q.X₁.homology n)
    (hi : Epi (HomologicalComplex.homologyMap i (n+1)))
    (hd : HomologicalComplex.homologyMap i (n+1) ≫ d = hP.δ (n+1) n (by simp))
    (he : HomologicalComplex.homologyMap j (n+1) ≫ e = hQ.δ (n+1) n (by simp))
    (x : K.homology (n+1)) :
    ∃ y : L.homology (n+1),
      HomologicalComplex.homologyMap m (n+1) y =
        HomologicalComplex.homologyMap v (n+1) x - HomologicalComplex.homologyMap w (n+1) x ∧
      e y = HomologicalComplex.homologyMap u n (d x) := by
  obtain ⟨t,rfl⟩ := (ModuleCat.epi_iff_surjective _).mp hi x
  let k := φ.τ₃ ≫ j
  refine ⟨HomologicalComplex.homologyMap k (n+1) t,?_,?_⟩
  · have h : HomologicalComplex.homologyMap k (n+1) ≫ HomologicalComplex.homologyMap m (n+1) =
        HomologicalComplex.homologyMap i (n+1) ≫
          (HomologicalComplex.homologyMap v (n+1) - HomologicalComplex.homologyMap w (n+1)) := by
      rw [← HomologicalComplex.homologyMap_comp,show k ≫ m = i ≫ (v - w) by
        unfold k
        rw [Category.assoc,h₃],HomologicalComplex.homologyMap_comp,HomologicalComplex.homologyMap_sub]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) t
  · have h : HomologicalComplex.homologyMap k (n+1) ≫ e =
        HomologicalComplex.homologyMap i (n+1) ≫ d ≫ HomologicalComplex.homologyMap u n := by
      unfold k
      rw [HomologicalComplex.homologyMap_comp,Category.assoc,he,← Category.assoc _ d,
        hd,← h₁,HomologicalComplex.HomologySequence.δ_naturality φ hP hQ]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) t

variable {X Y Z : TopCat.{0}} {U V : Set X} {S T : Set Y}
  (f g : X ⟶ Z) (m : Y ⟶ Z)
  (a : TopCat.of (U ∩ V : Set X) ⟶ TopCat.of (S ∩ T : Set Y))
  (b : TopCat.of U ⟶ TopCat.of S) (c : TopCat.of U ⟶ TopCat.of T)
  (hl : a ≫ overlapLeft Y S T = overlapLeft X U V ≫ b)
  (hr : a ≫ overlapRight Y S T = overlapLeft X U V ≫ c)
  (hf : inclusionQ X U ≫ f = b ≫ inclusionQ Y S ≫ m)
  (hg : inclusionQ X U ≫ g = c ≫ inclusionQ Y T ≫ m)
  (hv : inclusionQ X V ≫ f = inclusionQ X V ≫ g)

include hl hr hf hg hv in
theorem mv_difference (ho : IsOpen U) (hp : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hs : IsOpen S) (ht : IsOpen T) (hd : ∀ y : Y, y ∈ S ∨ y ∈ T)
    (n : ℕ) (x : Homology X (n+1)) :
    ∃ y : Homology Y (n+1), inducedQ m (n+1) y = inducedQ f (n+1) x - inducedQ g (n+1) x ∧
      mvBoundary Y S T hs ht hd n y = inducedQ a n (mvBoundary X U V ho hp hc n x) := by
  obtain ⟨φ,h₁,h₃⟩ := variation_chains f g m a b c hl hr hf hg hv
  let e := smallChainHomologyIso X (twoSetFamily X U V) rationalCoefficients
    (MayerVietoris.twoSetFamily_open X U V ho hp)
    (MayerVietoris.twoSetFamily_cover X U V hc) (n+1)
  exact lift_variation φ (subspaceSmallShortExact X U V rationalCoefficients)
    (subspaceSmallShortExact Y S T rationalCoefficients)
    (smallChainMap X (twoSetFamily X U V) rationalCoefficients)
    (smallChainMap Y (twoSetFamily Y S T) rationalCoefficients)
    (chainsQ.map a) (chainsQ.map f) (chainsQ.map g) (chainsQ.map m) h₁ h₃ n
    (singularMayerVietorisConnectingMap rationalCoefficients X U V ho hp hc n)
    (singularMayerVietorisConnectingMap rationalCoefficients Y S T hs ht hd n)
    (inferInstance : Epi e.hom)
    (small_inclusion_singularMayerVietorisConnectingMap rationalCoefficients X U V ho hp hc n)
    (small_inclusion_singularMayerVietorisConnectingMap rationalCoefficients Y S T hs ht hd n) x

end KingWalterExperiment
