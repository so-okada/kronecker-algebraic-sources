import KingWalterPoleRelativeEval
import KingWalterFrameTopology

/-! A frame comparison which preserves the support of the north ray.
Only the frame parameter moves during the homotopy, so the zero set
of the vector coordinate is fixed. This lets one transport the unit
relative fiber functional to a chart without an orientation hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open scoped unitInterval Topology

def zeroMapPair {B E : Type} [TopologicalSpace B] [NormedAddCommGroup E]
    (k : C(B,E)) (K : Set B) (hk : k ⁻¹' ({0} : Set E) ⊆ K) :
    TopPair.ofSubset (Kᶜ : Set (TopCat.of B)) ⟶
      TopPair.ofSubset (({0} : Set (TopCat.of E))ᶜ) :=
  TopPair.ofSubsetMap (TopCat.ofHom k) (fun _ h hz => h (hk hz))

def linearZeroPairIso {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (e : E ≃L[ℂ] V) :
    TopPair.ofSubset (({0} : Set (TopCat.of E))ᶜ) ≅
      TopPair.ofSubset (({0} : Set (TopCat.of V))ᶜ) :=
  TopPair.ofSubsetIso e.toHomeomorph (by
    intro z
    change ¬ z = 0 ↔ ¬ e z = 0
    constructor
    · intro h he
      exact h (e.injective (he.trans (map_zero e).symm))
    · intro h he
      exact h (by rw [he,map_zero]))

variable {B Z E V ι : Type} [TopologicalSpace B] [TopologicalSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (A : VectorBundleCore ℂ Z V ι)
    (q : B → Z) (t : B → E ≃ₗ[ℂ] V)
    (hq : Continuous q)
    (ht : ∀ e, Continuous (fun b => (⟨q b,t b e⟩ : A.TotalSpace)))

def frameNorthParam (p : C(B,B)) (k : C(B,E)) : C(B,poleSpace A) :=
  (frameSuspension A q t hq ht).hom.comp
    ⟨fun b => (p b,northFiber E (k b)),
      p.continuous.prodMk ((northFiber E).continuous.comp k.continuous)⟩

theorem frameNorthParam_maps (p : C(B,B)) (k : C(B,E)) (K : Set B)
    (hk : k ⁻¹' ({0} : Set E) ⊆ K) :
    Set.MapsTo (frameNorthParam A q t hq ht p k) Kᶜ (poleSouthComplement A) := by
  intro b hb
  left
  change t (p b) (k b) ≠ 0
  intro he
  exact hb (hk (Set.mem_singleton_iff.mpr
    ((t (p b)).injective (he.trans (map_zero _).symm))))

def frameNorthParamPair (p : C(B,B)) (k : C(B,E)) (K : Set B)
    (hk : k ⁻¹' ({0} : Set E) ⊆ K) :
    TopPair.ofSubset (Kᶜ : Set (TopCat.of B)) ⟶ TopPair.ofSubset (poleSouthComplement A) :=
  TopPair.ofSubsetMap (TopCat.ofHom (frameNorthParam A q t hq ht p k))
    (frameNorthParam_maps A q t hq ht p k K hk)

theorem frameNorthParam_homotopy {p₀ p₁ : C(B,B)} (H : p₀.Homotopy p₁)
    (k : C(B,E)) (K : Set B) (hk : k ⁻¹' ({0} : Set E) ⊆ K) (r : ℕ) :
    TopPair.singularHomologyMap (frameNorthParamPair A q t hq ht p₀ k K hk)
        rationalCoefficients r =
      TopPair.singularHomologyMap (frameNorthParamPair A q t hq ht p₁ k K hk)
        rationalCoefficients r := by
  let F : (frameNorthParam A q t hq ht p₀ k).Homotopy
      (frameNorthParam A q t hq ht p₁ k) :=
    { toFun := fun v =>
        frameSuspension A q t hq ht (H v,northFiber E (k v.2))
      continuous_toFun := (frameSuspension A q t hq ht).hom.continuous.comp
        (H.continuous.prodMk ((northFiber E).continuous.comp
          (k.continuous.comp continuous_snd)))
      map_zero_left := fun b => congrArg (fun w =>
        frameSuspension A q t hq ht (w,northFiber E (k b))) (H.apply_zero b)
      map_one_left := fun b => congrArg (fun w =>
        frameSuspension A q t hq ht (w,northFiber E (k b))) (H.apply_one b) }
  have hF : ∀ (τ : I) (b : B), b ∈ Kᶜ → F (τ,b) ∈ poleSouthComplement A := by
    intro τ b hb
    left
    change t (H (τ,b)) (k b) ≠ 0
    intro he
    exact hb (hk (Set.mem_singleton_iff.mpr
      ((t (H (τ,b))).injective (he.trans (map_zero _).symm))))
  exact (TopPair.ofSubsetHomotopy
    (g₀ := TopCat.ofHom (frameNorthParam A q t hq ht p₀ k))
    (g₁ := TopCat.ofHom (frameNorthParam A q t hq ht p₁ k))
    (B := (Kᶜ : Set (TopCat.of B))) (B' := poleSouthComplement A) F hF).congr_singularHomologyMap
      rationalCoefficients r

theorem frameNorthParam_factor (o : B) (k : C(B,E)) (K : Set B)
    (hk : k ⁻¹' ({0} : Set E) ⊆ K) :
    frameNorthParamPair A q t hq ht (ContinuousMap.const B o) k K hk =
      zeroMapPair k K hk ≫ (linearZeroPairIso (t o).toContinuousLinearEquiv).hom ≫
        northFiberPair V ≫ poleAtPair A (q o) := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro b
  rfl

/-- The local unit pairing transfers across a continuous frame on a
contractible chart whenever the section map is surjective on relative
homology. In the application that surjectivity is the linking-number
calculation on the punctured chart. -/
theorem frameNorth_relative_unit (o : B)
    (H : (ContinuousMap.id B).Homotopy (ContinuousMap.const B o))
    (k : C(B,E)) (K : Set B) (hk : k ⁻¹' ({0} : Set E) ⊆ K)
    (r : ℕ)
    (hks : Function.Surjective (TopPair.singularHomologyMap (zeroMapPair k K hk)
      rationalCoefficients r))
    (η : Dual ℚ ((TopPair.ofSubset (poleSouthComplement A)).singularHomology
      rationalCoefficients r : ModuleCat ℚ))
    (hd : ∃ z : Homology (TopCat.of (suspendedFiber V)) r,
      η ((TopPair.ofSubset (poleSouthComplement A)).singularHomologyπ
        rationalCoefficients r (inducedQ (poleAt A (q o)) r z)) = 1) :
    ∃ v : (TauCeti.localHomology rationalCoefficients K r : ModuleCat ℚ),
      η (TopPair.singularHomologyMap
        (frameNorthParamPair A q t hq ht (ContinuousMap.id B) k K hk)
        rationalCoefficients r v) = 1 := by
  let e := linearZeroPairIso (t o).toContinuousLinearEquiv
  let i := TopPair.singularHomologyMapIso rationalCoefficients e r
  obtain ⟨z,hz⟩ := poleFiber_relative_eval A (q o) r η hd
  obtain ⟨w,hw⟩ := ((ConcreteCategory.isIso_iff_bijective i.hom).1 inferInstance).2 z
  obtain ⟨v,hv⟩ := hks w
  refine ⟨v,?_⟩
  rw [frameNorthParam_homotopy A q t hq ht H k K hk r,
    frameNorthParam_factor A q t hq ht o k K hk]
  rw [TopPair.singularHomologyMap_comp,TopPair.singularHomologyMap_comp]
  change η (TopPair.singularHomologyMap (northFiberPair V ≫ poleAtPair A (q o))
    rationalCoefficients r (i.hom (TopPair.singularHomologyMap (zeroMapPair k K hk)
      rationalCoefficients r v))) = 1
  rw [hv,hw]
  exact hz

end KingWalterExperiment
