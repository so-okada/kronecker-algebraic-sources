import KingWalterVertexComparison
import KingWalterProductRanks
import KingWalterSingularDual

/-! Explicit comparison on the open refinement of the two bundle atlases.
The same argument works for both terms of the complex, with the first base
map given by the vertex frames and the second base map the identity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum
open scoped Topology Matrix
variable (D : Datum) (hz : Nonzero D) {Y : TopCat.{0}} (P : Presentation D Y)

variable {α : D.V → ℤ} (hα : degree D α = 1) {n : ℕ}
  (c : Fin n → Y) (f : Fin n → C(Y,ℝ)) (hf : SupportsFrames D hz P c f)


open KroneckerOrdinarySingularEuler CategoryTheory

def vertexBase (r : ℕ) := TopCat.of (vertexProduct D r)

theorem vertexBase_even (r : ℕ) : evenDual (vertexBase D r) = ⊤ := by
  classical
  have H := product_grassmann_ranks actualGeometry (fun v => r * D.dimension v) D.dimension
  exact (evenDual_iff _ H.1).mpr (product_grassmann_odd actualGeometry _ _)

def firstClassifier : Y ⟶ vertexBase D n :=
  TopCat.ofHom ⟨vertexMap D hz P hα c f hf,vertexMap_continuous D hz P hα c f hf⟩

def extendFirst (x : Y × Y) : vertexProduct D n × Y :=
  (vertexMap D hz P hα c f hf x.1,x.2)

theorem extendFirst_continuous : Continuous (extendFirst D hz P hα c f hf) :=
  ((vertexMap_continuous D hz P hα c f hf).comp continuous_fst).prodMk continuous_snd

def refined (i : Y × Y) (I : vertexPivots D n) : Set (Y × Y) :=
  commonChart D hz P hα c f hf i.1 I ×ˢ sectionDomain D hz P i.2

theorem refined_open (i : Y × Y) (I : vertexPivots D n) :
    IsOpen (refined D hz P hα c f hf i I) :=
  (commonChart_open D hz P hα c f hf i.1 I).prod (sectionDomain_spec D hz P i.2).1

theorem refined_cover (x : Y × Y) : ∃ I, x ∈ refined D hz P hα c f hf x I := by
  obtain ⟨I,h⟩ := commonChart_cover D hz P hα c f hf x.1
  exact ⟨I,h,(sectionDomain_spec D hz P x.2).2.1⟩

theorem refined_domains (i : Y × Y) (I : vertexPivots D n) (x : Y × Y)
    (h : x ∈ refined D hz P hα c f hf i I) :
    x ∈ pairDomain D hz P i ∧ extendFirst D hz P hα c f hf x ∈ mixedDomain D hz P (I,i.2) :=
  ⟨⟨h.1.1,h.2⟩,⟨h.1.2,h.2⟩⟩

variable {ι : Type} [Fintype ι] (s t : ι → D.V)

def compareBlocks (i : Y × Y) (I : vertexPivots D n)
    (x : refined D hz P hα c f hf i I) : Blocks D s t →L[ℂ] Blocks D s t :=
  blockChange D s t (comparisonGauge D hz P hα c f hf i.1 I ⟨x.val.1,x.property.1⟩) 1

theorem compareBlocks_continuous (i : Y × Y) (I : vertexPivots D n) :
    Continuous (compareBlocks D hz P hα c f hf s t i I) := by
  let p : refined D hz P hα c f hf i I → commonChart D hz P hα c f hf i.1 I :=
    fun x => ⟨x.val.1,x.property.1⟩
  have hp : Continuous p := continuous_subtypeVal.fst.subtype_mk _
  exact blockChange_continuous D s t (fun x => comparisonGauge D hz P hα c f hf i.1 I (p x))
    (fun _ => 1) (fun v => (comparisonGauge_continuous D hz P hα c f hf i.1 I v).comp hp)
      (fun _ => continuous_const)

theorem compareBlocks_bijective (i : Y × Y) (I : vertexPivots D n)
    (x : refined D hz P hα c f hf i I) :
    Function.Bijective (compareBlocks D hz P hα c f hf s t i I x) := by
  let g := comparisonGauge D hz P hα c f hf i.1 I ⟨x.val.1,x.property.1⟩
  change Function.Bijective (blockChange D s t g 1)
  refine ⟨Function.LeftInverse.injective (g := blockChange D s t g⁻¹ 1) ?_,
    Function.RightInverse.surjective (g := blockChange D s t g⁻¹ 1) ?_⟩
  · intro u
    rw [blockChange_comp,mul_inv_cancel,one_mul,blockChange_identity]
  · intro u
    rw [blockChange_comp,inv_mul_cancel,one_mul,blockChange_identity]

theorem compareBlocks_transition (i j : Y × Y) (I J : vertexPivots D n) (x : Y × Y)
    (hi : x ∈ refined D hz P hα c f hf i I) (hj : x ∈ refined D hz P hα c f hf j J)
    (u : Blocks D s t) :
    (mixedBundle D hz P hα n s t).coordChange (I,i.2) (J,j.2)
        (extendFirst D hz P hα c f hf x) (compareBlocks D hz P hα c f hf s t i I ⟨x,hi⟩ u) =
      compareBlocks D hz P hα c f hf s t j J ⟨x,hj⟩
        ((homBundle D s t hz P hα).coordChange i j x u) := by
  simp only [mixedBundle,homBundle,extendFirst,compareBlocks,blockChange_comp,
    mul_one,one_mul]
  rw [comparisonGauge_change D hz P hα c f hf j.1 i.1 J I x.1 hj.1 hi.1]

end KingWalterExperiment
