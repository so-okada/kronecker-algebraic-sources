import KroneckerManuscriptCoverStableCoordinates
import KroneckerManuscriptDeckClassRelation
import KroneckerUniversalCoverDeckTransport
import KroneckerManuscriptLocalizationIndex

/-! Stable deck classes on an arbitrary universal cover in Lemma 7.79.
The index equivalence preserves dimensions and existence of a stable representation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KroneckerUniversalCoverStableIndex
open KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerManuscriptCoverClasses KroneckerManuscriptCoverStableCoordinates
open KroneckerUniversalCoverWordIso KroneckerUniversalCoverDeckTransport
open KroneckerFiniteSupportDeckRepresentationTransport
open KroneckerManuscriptBipartiteStability KroneckerManuscriptCoverParameters
open KroneckerUniversalWordBaseProjection KroneckerWordParity KroneckerReducedColorWords
open KroneckerManuscriptLocalizationIndex KroneckerFiniteSupportStability
attribute [local instance] Classical.decEq Classical.propDecidable

variable {Q : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal)

theorem vector_support (d : DimVecFin Q) : (vector d).support=d.property.toFinset := by
  ext v
  simp only [Finsupp.mem_support_iff,vector_apply,Set.Finite.mem_toFinset,VecSupp,Set.mem_ofPred_eq]
  omega

def wordDimension (d : DimVecFin Q) : Word →₀ ℕ := pullDimension (wordIso p hp) (vector d)

theorem inverse_side (v : Q.Vert) : parity ((vertexEquiv p hp).symm v)=(coloring p).side v := by
  have h := wordIso_side p hp ((vertexEquiv p hp).symm v)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem source_sum (d : DimVecFin Q) :
    (wordDimension p hp d).sum (fun w n => if parity w=0 then n else 0)=VecSrcDim (bipartition p) d := by
  rw [wordDimension,pullDimension,Finsupp.equivCongrLeft_apply,Finsupp.sum_equivMapDomain]
  change (vector d).sum (fun v n => if parity ((vertexEquiv p hp).symm v)=0 then n else 0)=_
  simp_rw [inverse_side]
  simp only [Finsupp.sum,vector_support,vector_apply,VecSrcDim]
  apply Finset.sum_congr rfl
  intro v _
  change (if (if p.vertex v=true then 1 else 0)=0 then d.val v else 0)=
    (if p.vertex v=false then d.val v else 0)
  rcases Bool.eq_false_or_eq_true (p.vertex v) with h|h <;> simp [h]

theorem sink_sum (d : DimVecFin Q) :
    (wordDimension p hp d).sum (fun w n => if parity w=1 then n else 0)=VecSnkDim (bipartition p) d := by
  rw [wordDimension,pullDimension,Finsupp.equivCongrLeft_apply,Finsupp.sum_equivMapDomain]
  change (vector d).sum (fun v n => if parity ((vertexEquiv p hp).symm v)=1 then n else 0)=_
  simp_rw [inverse_side]
  simp only [Finsupp.sum,vector_support,vector_apply,VecSnkDim]
  apply Finset.sum_congr rfl
  intro v _
  change (if (if p.vertex v=true then 1 else 0)=1 then d.val v else 0)=
    (if p.vertex v=true then d.val v else 0)
  rcases Bool.eq_false_or_eq_true (p.vertex v) with h|h <;> simp [h]

theorem compatible_iff (d : DimVecFin Q) (a b : ℕ) :
    (wordDimension p hp d).mapDomain baseVertex=pairDimension a b ↔ d ∈ CovDim p a b := by
  rw [KroneckerManuscriptCoverParameters.compatible_iff,source_sum,sink_sum]
  rfl

theorem weight_pull (a b : ℕ) :
    (fun w => negativeVertexWeight (bipartition p) a b ((vertexEquiv p hp) w)) =
      negativeWeight a b ∘ baseVertex := by
  funext w
  have h := wordIso_side p hp w
  change (if p.vertex ((vertexEquiv p hp) w)=false then (b:ℤ) else -(a:ℤ)) = _
  simp only [Function.comp_apply,negativeWeight,baseVertex]
  have hh : (parity w=0) ↔ p.vertex ((vertexEquiv p hp) w)=false := by
    rw [←h]
    change (if p.vertex ((vertexEquiv p hp) w)=true then 1 else 0)=0 ↔ _
    cases p.vertex ((vertexEquiv p hp) w) <;> simp
  simp only [Fin.ext_iff,Fin.val_zero]
  by_cases h0 : parity w=0
  · simp only [ite_eq_left h0,ite_eq_left (hh.mp h0)]
  · simp only [ite_eq_right h0,ite_eq_right (fun h1 => h0 (hh.mpr h1))]

def finiteVectorEquiv : DimVecFin Q ≃ (Q.Vert →₀ ℕ) where
  toFun := vector
  invFun f := ⟨f,by
    have h : VecSupp (fun v => f v)=Function.support f := by ext v; simp [VecSupp]; omega
    rw [h]
    exact f.hasFiniteSupport⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := by ext v; rfl

def wordDimensionEquiv : DimVecFin Q ≃ (Word →₀ ℕ) :=
  finiteVectorEquiv.trans (Finsupp.equivCongrLeft (vertexEquiv p hp).symm)

theorem wordDimensionEquiv_apply (d : DimVecFin Q) : wordDimensionEquiv p hp d=wordDimension p hp d := rfl

theorem stable_iff (a b : ℕ) (ha : 0<a) (d : DimVecFin Q) (hd : d ∈ CovDim p a b) :
    HasStableRepresentation p d ↔
      ∃ S : KroneckerFiniteQuiverHom.Representation coloredCoverQuiver.source coloredCoverQuiver.target
          (fun w => wordDimension p hp d w),
        FiniteSupportStable (wordDimension p hp d) (negativeWeight a b ∘ baseVertex) S := by
  rw [hasStable_iff p a b ha d hd]
  constructor
  · rintro ⟨S,hS⟩
    refine ⟨pullRepresentation (wordIso p hp) (vector d) S,?_⟩
    have h := (wordIso_stable_iff p hp (vector d) (negativeVertexWeight (bipartition p) a b) S).mpr hS
    change FiniteSupportStable (wordDimension p hp d)
      (fun w => negativeVertexWeight (bipartition p) a b (vertexEquiv p hp w)) _ at h
    rw [weight_pull] at h
    exact h
  · rintro ⟨S,hS⟩
    obtain ⟨T,hT⟩ := (pullRepresentationEquiv (wordIso p hp) (vector d)).surjective S
    refine ⟨T,(wordIso_stable_iff p hp (vector d) (negativeVertexWeight (bipartition p) a b) T).mp ?_⟩
    change FiniteSupportStable (wordDimension p hp d)
      (fun w => negativeVertexWeight (bipartition p) a b (vertexEquiv p hp w)) _
    rw [weight_pull]
    change pullRepresentation (wordIso p hp) (vector d) T = S at hT
    rw [hT]
    exact hS

theorem class_eq_iff (d e : DimVecFin Q) :
    Quiver.DeckClass p.toHom d.val=Quiver.DeckClass p.toHom e.val ↔
      KroneckerDeckDimensionClasses.dimensionSetoid.r (wordDimension p hp d) (wordDimension p hp e) :=
  (KroneckerManuscriptDeckClassRelation.class_eq_iff p.toHom d.val e.val).trans
    (relation_iff p hp (vector d) (vector e))

def indexOfDimension (a b : ℕ) (ha : 0<a) (d : DimVecFin Q)
    (hd : d ∈ CovDim p a b) (hs : HasStableRepresentation p d) : Index a b := by
  refine ⟨Quotient.mk KroneckerDeckDimensionClasses.dimensionSetoid (wordDimension p hp d),?_⟩
  obtain ⟨S,hS⟩ := (stable_iff p hp a b ha d hd).mp hs
  have hc := (compatible_iff p hp d a b).mpr hd
  exact ⟨⟨wordDimension p hp d,S⟩,compatible_nonzero _ a b ha hc,hc,hS,rfl⟩

theorem indexOfDimension_value (a b : ℕ) (ha : 0<a) (d : DimVecFin Q)
    (hd : d ∈ CovDim p a b) (hs : HasStableRepresentation p d) :
    (indexOfDimension p hp a b ha d hd hs).val =
      Quotient.mk KroneckerDeckDimensionClasses.dimensionSetoid (wordDimension p hp d) := rfl

def classWitness (a k : ℕ) (A : StCovClass p a k) : DimVecFin Q := A.property.choose

theorem classWitness_spec (a k : ℕ) (A : StCovClass p a k) :
    classWitness p a k A ∈ CovDim p a (a+k) ∧
    HasStableRepresentation p (classWitness p a k A) ∧
    Quiver.DeckClass p.toHom (classWitness p a k A).val=A.val := A.property.choose_spec

def indexMap (a k : ℕ) (ha : 0<a) (A : StCovClass p a k) : Index a (a+k) :=
  indexOfDimension p hp a (a+k) ha (classWitness p a k A)
    (classWitness_spec p a k A).1 (classWitness_spec p a k A).2.1

theorem indexMap_value (a k : ℕ) (ha : 0<a) (A : StCovClass p a k) :
    (indexMap p hp a k ha A).val =
      Quotient.mk KroneckerDeckDimensionClasses.dimensionSetoid (wordDimension p hp (classWitness p a k A)) := rfl

theorem indexMap_injective (a k : ℕ) (ha : 0<a) : Function.Injective (indexMap p hp a k ha) := by
  intro A B he
  have h := congrArg Subtype.val he
  rw [indexMap_value,indexMap_value] at h
  have hc := (class_eq_iff p hp _ _).mpr (Quotient.exact h)
  rw [(classWitness_spec p a k A).2.2,(classWitness_spec p a k B).2.2] at hc
  exact Subtype.ext hc

theorem indexMap_surjective (a k : ℕ) (ha : 0<a) : Function.Surjective (indexMap p hp a k ha) := by
  rintro ⟨q,S,hn,hD,hS,hq⟩
  let d := (wordDimensionEquiv p hp).symm S.1
  have hdword : wordDimension p hp d=S.1 := (wordDimensionEquiv p hp).apply_symm_apply S.1
  have hd : d ∈ CovDim p a (a+k) := (compatible_iff p hp d a (a+k)).mp (hdword.symm ▸ hD)
  have hs : HasStableRepresentation p d := by
    apply (stable_iff p hp a (a+k) ha d hd).mpr
    rw [hdword]
    exact ⟨S.2,hS⟩
  let A : StCovClass p a k := ⟨Quiver.DeckClass p.toHom d.val,d,hd,hs,rfl⟩
  refine ⟨A,Subtype.ext ?_⟩
  rw [indexMap_value]
  have hc := (class_eq_iff p hp (classWitness p a k A) d).mp (classWitness_spec p a k A).2.2
  exact (Quotient.sound hc).trans ((congrArg (Quotient.mk KroneckerDeckDimensionClasses.dimensionSetoid) hdword).trans hq)

/-- Lemma 7.79. For a positive source dimension, stable deck classes of dimension (a,a+k)
correspond to the canonical localization indices. -/
def indexEquiv (a k : ℕ) (ha : 0<a) : StCovClass p a k ≃ Index a (a+k) :=
  Equiv.ofBijective (indexMap p hp a k ha)
    ⟨indexMap_injective p hp a k ha,indexMap_surjective p hp a k ha⟩

include hp in
/-- Claim 2 of Lemma 7.79 (`lem:cover-localization-sum`, p. 161).
Only finitely many deck classes admit a stable representation. -/
theorem stableClasses_finite (a k : ℕ) (ha : 0<a) : Finite (StCovClass p a k) :=
  Finite.of_injective (indexEquiv p hp a k ha) (indexEquiv p hp a k ha).injective

end KroneckerUniversalCoverStableIndex
