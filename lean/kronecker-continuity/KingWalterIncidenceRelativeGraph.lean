import KingWalterLocalRelativeUnit
import KingWalterGraphParallel
import KingWalterIncidenceSlices
import KingWalterProductPaths

/-! Pull the normalized relative polar functional over the moving
incidence graph. Each point of the graph has a unit local pairing,
by the actual isolated section zero. This is a relative statement:
it does not presuppose an absolute fundamental cycle. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace KingWalterExperiment
open CategoryTheory AlgebraicTopology Module
open DifferentialGeometry.Homology KingDimcaExperiment KroneckerOrdinarySingularEuler
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerAllMPublishedDatum KroneckerApplicationScope
open scoped Topology

variable {Y X Z V ι : Type} [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace Z]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  (A : VectorBundleCore ℂ Z V ι)

def graphSectionPair (u : C(Y,X)) (q : TopCat.of (Y × X) ⟶ TopCat.of Z)
    (s : Y × X → V) (hs : Continuous (fun p => (⟨q p,s p⟩ : A.TotalSpace)))
    (hz : ∀ y x, s (y,x) = 0 ↔ x = u y) :
    TopPair.ofSubset ((movingGraph u)ᶜ : Set (TopCat.of (Y × X))) ⟶
      TopPair.ofSubset (poleSouthComplement A) :=
  TopPair.ofSubsetMap (TopCat.ofHom (sectionNorth A q s hs))
    (fun p hp => Or.inl (fun h => hp ((hz p.1 p.2).mp h)))

def graphSlicePair (u : C(Y,X)) (y : Y) :
    TopPair.ofSubset (({u y} : Set (TopCat.of X))ᶜ) ⟶
      TopPair.ofSubset ((movingGraph u)ᶜ : Set (TopCat.of (Y × X))) :=
  TopPair.ofSubsetMap (TopCat.ofHom (graphSliceMap y))
    (fun _ h hz => h (graphSliceMap_support u y (Set.mem_singleton _) hz))

theorem graphSectionPair_slice (u : C(Y,X)) (q : TopCat.of (Y × X) ⟶ TopCat.of Z)
    (s : Y × X → V) (hs : Continuous (fun p => (⟨q p,s p⟩ : A.TotalSpace)))
    (hz : ∀ y x, s (y,x) = 0 ↔ x = u y) (y : Y) :
    graphSlicePair u y ≫ graphSectionPair A u q s hs hz =
      isolatedNorthPair A (TopCat.ofHom (graphSliceMap y) ≫ q)
        (fun x => s (y,x)) (u y) (hs.comp (graphSliceMap y).continuous)
        (fun x h => (hz y x).mp h) := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro x
  rfl

theorem relative_graph_unit (u : C(Y,X)) (q : TopCat.of (Y × X) ⟶ TopCat.of Z)
    (s : Y × X → V) (hs : Continuous (fun p => (⟨q p,s p⟩ : A.TotalSpace)))
    (hz : ∀ y x, s (y,x) = 0 ↔ x = u y)
    (r : ℕ) (η : Dual ℚ ((TopPair.ofSubset (poleSouthComplement A)).singularHomology
      rationalCoefficients r : ModuleCat ℚ))
    (hlocal : ∀ y : Y, ∃ v : (TauCeti.localHomology rationalCoefficients {u y} r : ModuleCat ℚ),
      η (TopPair.singularHomologyMap
        (isolatedNorthPair A (TopCat.ofHom (graphSliceMap y) ≫ q)
          (fun x => s (y,x)) (u y) (hs.comp (graphSliceMap y).continuous)
          (fun x h => (hz y x).mp h)) rationalCoefficients r v) = 1) :
    ∃ ψ : Dual ℚ (TauCeti.localHomology rationalCoefficients
        (movingGraph u) r : ModuleCat ℚ),
      ∀ y : Y, ∃ v : (TauCeti.localHomology rationalCoefficients {u y} r : ModuleCat ℚ),
        ψ (graphLocalAt u y r v) = 1 := by
  let F := graphSectionPair A u q s hs hz
  refine ⟨η.comp (TopPair.singularHomologyMap F rationalCoefficients r).hom,?_⟩
  intro y
  obtain ⟨v,hv⟩ := hlocal y
  refine ⟨v,?_⟩
  change η ((TopPair.singularHomologyMap (graphSlicePair u y) rationalCoefficients r ≫
      TopPair.singularHomologyMap F rationalCoefficients r) v) = 1
  rw [← TopPair.singularHomologyMap_comp]
  dsimp only [F]
  rw [graphSectionPair_slice]
  exact hv

/-- For the same incidence class used by the cup-product argument, a
relative functional on the moving graph gives unit evaluations at all
of its distinguished points. The task thereafter is to extend the
local orientations from this graph across the projective directions. -/
theorem incidence_relative_graph (D : Datum) (ha : Acyclic D) (hz : Nonzero D)
    (hb : Balanced D) (hi : Indivisible D) (hd : 0 < modelDimension D)
    (hne : Nonempty (canonical D)) :
    let Y := canonical D
    ∃ b : ℕ, ∃ g : Y ⟶ vertexBase D b, evenDual (vertexBase D b) = ⊤ ∧
    ∃ n : ℕ,
    let H := Fin n → VertexSpace D
    let T := Projectivization ℂ H
    let r := 2 * (modelDimension D + (finrank ℂ H - 1))
    ∃ u : C(Y,T), ∃ w : TotalDual (TopCat.of ((vertexProduct D b × Y) × T)),
      (∀ i, i ≠ r → w i = 0) ∧
      let δ := pullDual (incidenceClassifier g T) w
      (∀ a, singularCup (incidenceSpace Y T) δ (pullDual (forgetParameter Y T ≫ firstMap Y) a) =
        singularCup (incidenceSpace Y T) δ (pullDual (forgetParameter Y T ≫ secondMap Y) a)) ∧
      (∀ x : Y, pointIndex (TopCat.of (Y × T)) (x,u x) r
        (pullDual (sliceInclusion Y T x) δ)) ∧
      ∃ ψ : Dual ℚ (TauCeti.localHomology rationalCoefficients
        (movingGraph (incidenceGraphPoint u)) r : ModuleCat ℚ),
        ∀ x : Y, ∃ v : (TauCeti.localHomology rationalCoefficients
          ({(x,u x)} : Set (Y × T)) r : ModuleCat ℚ),
          ψ (graphLocalAt (incidenceGraphPoint u) x r v) = 1 := by
  intro Y
  obtain ⟨b,g,he,n,R,_,_,A,σ,u,hc,hz',hl,hr,c,μ,z,hm,_,hdeg,hfib,hs,hout,hcup⟩ :=
    incidence_class D ha hz hb hi hd hne
  let H := Fin n → VertexSpace D
  let T := Projectivization ℂ H
  let E := StableModel (VertexSpace D) (ArrowCoords D) H
  let w := pullDual (poleMap A 1 one_ne_zero) c
  let r := 2 * (modelDimension D + (finrank ℂ H - 1))
  have hp : 0 < finrank ℝ E := by rw [hr]; omega
  refine ⟨b,g,he,n,u,w,?_,hcup,?_,?_⟩
  · intro j hj
    have hn : j ≠ finrank ℝ E := fun h => hj (h.trans hr)
    apply LinearMap.ext
    intro y
    change c j (inducedQ (poleMap A 1 one_ne_zero) j y) = 0
    rw [hdeg j hn]
    rfl
  · intro x
    let : T2Space (canonical D) :=
      KingDimcaExperiment.stableOrbit_t2Space D.source D.target D.dimension D.weight
    let : CompactSpace (canonical D) := canonical_compact D ha hb hi
    let : T2Space T := projective_separated H
    let : CompactSpace T := projective_compact H
    let j := sliceInclusion Y T x
    let q := j ≫ incidenceClassifier g T
    let s := fun p : Y × T => σ ((x,p.1),p.2)
    obtain ⟨M,F,_,_,hlink⟩ := hl x
    have hzero (p : Y × T) (h : s p = 0) : p = (x,u x) :=
      Prod.ext ((hz' x p.1 p.2).mp h).1 ((hz' x p.1 p.2).mp h).2
    have h := bundle_point_index A (X := TopCat.of (Y × T))
      (E := ColumnModel D M F (LinearMap.ker (R (g x,x)))) q s (x,u x)
      (hc.comp j.hom.continuous) hzero hlink hp c
      ⟨z,(hfib _ z).trans hm⟩ hs
    rw [hr] at h
    exact (congrArg (pointIndex (TopCat.of (Y × T)) (x,u x) r)
      (pullDual_comp j (incidenceClassifier g T) w)).mp h
  · let u' := incidenceGraphPoint u
    let q : TopCat.of (Y × (Y × T)) ⟶ TopCat.of ((vertexProduct D b × Y) × T) :=
      TopCat.ofHom ⟨fun p => ((g p.1,p.2.1),p.2.2),
        ((g.hom.continuous.comp continuous_fst).prodMk continuous_snd.fst).prodMk
          continuous_snd.snd⟩
    let s := fun p : Y × (Y × T) => σ ((p.1,p.2.1),p.2.2)
    have hsec : Continuous (fun p => (⟨q p,s p⟩ : A.TotalSpace)) :=
      hc.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)
    have hzero (x : Y) (p : Y × T) : s (x,p) = 0 ↔ p = u' x := by
      constructor
      · intro h
        exact Prod.ext ((hz' x p.1 p.2).mp h).1 ((hz' x p.1 p.2).mp h).2
      · intro h
        exact (hz' x p.1 p.2).mpr ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    obtain ⟨η,_,hη⟩ := pole_relative_normalization A c hs (finrank ℝ E)
      (fun x => ⟨z,(hfib x z).trans hm⟩)
    let η' : Dual ℚ ((TopPair.ofSubset (poleSouthComplement A)).singularHomology
      rationalCoefficients (finrank ℝ E) : ModuleCat ℚ) := η
    have hψ := relative_graph_unit A u' q s hsec hzero (finrank ℝ E) η' (by
      intro x
      obtain ⟨M,F,_,_,hlink⟩ := hl x
      let j := TopCat.ofHom (graphSliceMap (X := Y × T) x) ≫ q
      exact bundle_point_relative_unit (ColumnModel D M F (LinearMap.ker (R (g x,x))))
        A j (fun p => s (x,p)) (u' x)
        (hsec.comp (graphSliceMap x).continuous) (fun p h => (hzero x p).mp h)
        hlink hp η' (hη (j (u' x))))
    rw [hr] at hψ
    exact hψ

end KingWalterExperiment
