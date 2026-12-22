import KroneckerAlgebraicDeck
import KroneckerUniversalDimensionClassStatistics

/-!
# Lemma 7.76(1) on the specified stable complex locus

The morphism on the entire semi-invariant Proj and its inverse restrict
to precisely the stable complex points of the principal-bundle comparison.
The calculation uses the two dimension totals, without coprimality.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open KroneckerPublishedModuli Reineke

namespace Reineke.Relabel.Change
variable {D E : Datum} (e : Change D E)

/-- Lemma 7.76(1). A complex point is stable exactly when its image is stable.
Here the predicate is the one used in `ProjPoints.stablePoints`. -/
theorem stablePrime_iff (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (kz : Nonzero E) (ka : Acyclic E) (kb : Balanced E) (x : ProjPoints.Points E) :
    King.StablePrime (ProjPoints.forget (ComplexPoints.map e.proj e.proj_over x)) ↔
      King.StablePrime (ProjPoints.forget x) := by
  constructor
  · intro h
    obtain ⟨y,hy⟩ := e.symm.maps_stable_points kz ka kb hz ha hb
      ⟨ComplexPoints.map e.proj e.proj_over x,h⟩
    change (x.hom ≫ e.proj) ≫ e.symm.proj = (ProjPoints.pointOf y).hom at hy
    rw [Category.assoc, e.proj_cancel, Category.comp_id] at hy
    rw [show x = ProjPoints.pointOf y from ComplexPoints.ext hy]
    exact (show {p : ProjPoints.Points E // King.StablePrime (ProjPoints.forget p)} from y).property
  · intro h
    obtain ⟨y,hy⟩ := e.maps_stable_points hz ha hb kz ka kb ⟨x,h⟩
    rw [show ComplexPoints.map e.proj e.proj_over x = ProjPoints.pointOf y from ComplexPoints.ext hy]
    exact (show {p : ProjPoints.Points D // King.StablePrime (ProjPoints.forget p)} from y).property

end Reineke.Relabel.Change

namespace KroneckerDeckModuliTransport
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerManuscriptCoverClasses KroneckerManuscriptCoverStableCoordinates
open KroneckerManuscriptBipartiteStability KroneckerUniversalCoverStableIndex
open KroneckerManuscriptFiniteCoordinateStability
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal)

include hp in
theorem deck_covDim (a b : ℕ) (δ : Quiver.Deck p.toHom) (d : DimVecFin Q)
    (hd : d ∈ KroneckerManuscriptCoverClasses.CovDim p a b) :
    deckAction p δ d ∈ KroneckerManuscriptCoverClasses.CovDim p a b := by
  have hr := (KroneckerManuscriptDeckClassRelation.mem_class_iff p.toHom _ _).mp
    (deckAction_mem_class p δ d)
  have hc := (KroneckerManuscriptDeckClassRelation.class_eq_iff p.toHom _ _).mpr hr
  have he := KroneckerUniversalDimensionClassStatistics.related_base
    ((KroneckerUniversalCoverStableIndex.class_eq_iff p hp d (deckAction p δ d)).mp hc)
  exact (compatible_iff p hp _ a b).mp (he.symm.trans ((compatible_iff p hp d a b).mpr hd))

/-- The hypothesis on d in Lemma 7.76 supplies the three hypotheses of the
complex-point comparison for the actual support quiver. -/
theorem deck_hypotheses (a b : ℕ) (ha : 0 < a) (d : DimVecFin Q)
    (hd : d ∈ KroneckerManuscriptCoverClasses.CovDim p a b) :
    Nonzero (deckDatum p hp a b d) ∧ Acyclic (deckDatum p hp a b d) ∧
      Balanced (deckDatum p hp a b d) := by
  have hs : VecSrcDim (bipartition p) d = a := hd.1
  have ht : VecSnkDim (bipartition p) d = b := hd.2
  refine ⟨?_,?_,?_⟩
  · intro hz
    have hn : (vector d).support.Nonempty := by
      by_contra he
      have hem := Finset.not_nonempty_iff_eq_empty.mp he
      rw [vector_support] at hem
      simp [VecSrcDim, hem] at hs
      omega
    obtain ⟨v,hv⟩ := hn
    exact (Finsupp.mem_support_iff.mp hv) (congrFun hz ⟨v,hv⟩)
  · refine ⟨fun v => if p.vertex v.val = true then 1 else 0, ?_⟩
    intro i
    have hf : p.vertex (Q.source i.val) = false := (bipartition p).source_mem i.val
    have hg : p.vertex (Q.target i.val) = true := (bipartition p).target_mem i.val
    change (if p.vertex (Q.source i.val) = true then 1 else 0 : ℕ) <
      (if p.vertex (Q.target i.val) = true then 1 else 0 : ℕ)
    simp [hf,hg]
  · have h := sum_weight (bipartition p) (vector d).support (fun v => vector d v) a b
    have he : (∑ v ∈ (vector d).support, negativeVertexWeight (bipartition p) a b v *
        (vector d v : ℤ)) = 0 := by
      rw [h,vector_support]
      change -positiveWeight a b (VecSrcDim (bipartition p) d) (VecSnkDim (bipartition p) d) = 0
      rw [hs,ht,positiveWeight]
      ring
    exact (Finset.sum_attach (vector d).support
      (fun v => negativeVertexWeight (bipartition p) a b v * (vector d v : ℤ))).trans he

/-- Lemma 7.76(1). The ambient scheme isomorphism induced by δ preserves
and reflects the actual stable complex locus for the given covering. -/
theorem deck_stablePrime_iff (a b : ℕ) (ha : 0 < a) (δ : Quiver.Deck p.toHom)
    (d : DimVecFin Q) (hd : d ∈ KroneckerManuscriptCoverClasses.CovDim p a b)
    (x : ProjPoints.Points (deckDatum p hp a b d)) :
    King.StablePrime (ProjPoints.forget (ComplexPoints.map (deckChange p hp a b δ d).proj
      (deckChange p hp a b δ d).proj_over x)) ↔ King.StablePrime (ProjPoints.forget x) := by
  obtain ⟨hz,hy,hw⟩ := deck_hypotheses p hp a b ha d hd
  obtain ⟨kz,ky,kw⟩ := deck_hypotheses p hp a b ha _ (deck_covDim p hp a b δ d hd)
  exact (deckChange p hp a b δ d).stablePrime_iff kz ky kw hz hy hw x

end KroneckerDeckModuliTransport
