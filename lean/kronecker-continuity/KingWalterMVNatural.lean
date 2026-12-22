import KingWalterMVChain
import KingWalterMVFactor
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! Naturality of the pinned Mayer–Vietoris boundary map under
a map carrying each member of one two-set cover into the corresponding member. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace KingWalterExperiment
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler

theorem compare_boundaries {K L : ChainComplex (ModuleCat.{0} ℚ) ℕ}
    {P Q : ShortComplex (ChainComplex (ModuleCat.{0} ℚ) ℕ)}
    (φ : P ⟶ Q) (hP : P.ShortExact) (hQ : Q.ShortExact)
    (i : P.X₃ ⟶ K) (j : Q.X₃ ⟶ L) (u : P.X₁ ⟶ Q.X₁) (v : K ⟶ L)
    (h₁ : φ.τ₁ = u) (h₃ : φ.τ₃ ≫ j = i ≫ v)
    (n : ℕ) (d : K.homology (n+1) ⟶ P.X₁.homology n)
    (e : L.homology (n+1) ⟶ Q.X₁.homology n)
    (hi : Epi (HomologicalComplex.homologyMap i (n+1)))
    (hd : HomologicalComplex.homologyMap i (n+1) ≫ d = hP.δ (n+1) n (by simp))
    (he : HomologicalComplex.homologyMap j (n+1) ≫ e = hQ.δ (n+1) n (by simp)) :
    d ≫ HomologicalComplex.homologyMap u n =
      HomologicalComplex.homologyMap v (n+1) ≫ e := by
  apply (cancel_epi (HomologicalComplex.homologyMap i (n+1))).mp
  rw [← Category.assoc,hd,← h₁,HomologicalComplex.HomologySequence.δ_naturality φ hP hQ]
  symm
  rw [← Category.assoc,← HomologicalComplex.homologyMap_comp,← h₃,
    HomologicalComplex.homologyMap_comp,Category.assoc,he]

variable {X Y : TopCat.{0}} {U V : Set X} {S T : Set Y}
  (f : X ⟶ Y) (h : Set.MapsTo f U S) (k : Set.MapsTo f V T)
  (ho : IsOpen U) (hv : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V)
  (hs : IsOpen S) (ht : IsOpen T) (hd : ∀ y : Y, y ∈ S ∨ y ∈ T)

theorem mv_naturality (n : ℕ) (x : Homology X (n+1)) :
    inducedQ (restrictQ f (h.inter_inter k)) n (mvBoundary X U V ho hv hc n x) =
      mvBoundary Y S T hs ht hd n (inducedQ f (n+1) x) := by
  obtain ⟨φ,h₁,h₃⟩ := cover_chain_comparison f h k
  let D := singularMayerVietorisConnectingMap rationalCoefficients X U V ho hv hc n
  let D' := singularMayerVietorisConnectingMap rationalCoefficients Y S T hs ht hd n
  have he : D ≫ HomologicalComplex.homologyMap (chainsQ.map (restrictQ f (h.inter_inter k))) n =
      HomologicalComplex.homologyMap (chainsQ.map f) (n+1) ≫ D' := by
    let e := smallChainHomologyIso X (twoSetFamily X U V) rationalCoefficients
      (MayerVietoris.twoSetFamily_open X U V ho hv)
      (MayerVietoris.twoSetFamily_cover X U V hc) (n+1)
    exact compare_boundaries φ (subspaceSmallShortExact X U V rationalCoefficients)
      (subspaceSmallShortExact Y S T rationalCoefficients)
      (smallChainMap X (twoSetFamily X U V) rationalCoefficients)
      (smallChainMap Y (twoSetFamily Y S T) rationalCoefficients)
      (chainsQ.map (restrictQ f (h.inter_inter k))) (chainsQ.map f)
      h₁ h₃ n D D' (inferInstance : Epi e.hom)
      (small_inclusion_singularMayerVietorisConnectingMap rationalCoefficients X U V ho hv hc n)
      (small_inclusion_singularMayerVietorisConnectingMap rationalCoefficients Y S T hs ht hd n)
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x

end KingWalterExperiment
