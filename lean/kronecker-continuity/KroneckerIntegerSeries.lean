import KroneckerManuscriptBranchCounting
import KroneckerBranchClassFiniteness

/-! The three series in Definition 7.46 (`def:branch-series`, p. 128)
have coefficients in ℤ[y₀,y₁,y₂]. The equalities `srcSeries_eq` and `snkSeries_eq`
identify the series with the enumerators in the two recursions of Lemma 7.48.
The leaf derivative is taken coefficientwise in the series variable t. -/
set_option autoImplicit false
noncomputable section
namespace KroneckerIntegerSeries
open scoped BigOperators
open KroneckerManuscriptBranchCounting
open KroneckerBranchClassWeights KroneckerBranchWeights KroneckerGradedProfileWeights
open KroneckerFiniteBranchClasses KroneckerActualBranchSeries KroneckerBranchClassRelations
attribute [local instance] Classical.propDecidable

abbrev IntLeafPoly := MvPolynomial (Fin 3) ℤ

/-- Extend the coefficients of the three leaf variables from ℤ to ℚ. -/
def castPoly : IntLeafPoly →+* LeafPoly := MvPolynomial.map (Int.castRingHom ℚ)

def source (d : Fin 3) : PowerSeries IntLeafPoly := sourceSeries MvPolynomial.X d

def sink (d : Fin 3) : PowerSeries IntLeafPoly := sinkSeries MvPolynomial.X d

def tree : PowerSeries IntLeafPoly := PowerSeries.mk (fun n =>
  ∑ q : KroneckerLabelledTreeClassCount.TreeClass (Fin n) (Fin (2*n+1)),
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm
        (KroneckerTreeLeafEnumerator.leafProfile (Fin n) (Fin (2*n+1)) q)) 1)

theorem source_weight_cast {I J : Type} [Fintype I] [Fintype J] {d : Fin 3}
    (q : SourceClass I J d) :
    castPoly (sourceClassWeight (1 : IntLeafPoly) MvPolynomial.X q) =
      sourceClassWeight (1 : LeafPoly) MvPolynomial.X q := by
  induction q using Quotient.inductionOn with
  | _ S => simp [sourceClassWeight, sourceWeight, gradedWeight, castPoly]

theorem sink_weight_cast {I J : Type} [Fintype I] [Fintype J] {d : Fin 3}
    (q : SinkClass I J d) :
    castPoly (sinkClassWeight (1 : IntLeafPoly) MvPolynomial.X q) =
      sinkClassWeight (1 : LeafPoly) MvPolynomial.X q := by
  induction q using Quotient.inductionOn with
  | _ S => simp [sinkClassWeight, sinkWeight, gradedWeight, castPoly]

theorem source_cast (d : Fin 3) : PowerSeries.map castPoly (source d) = T d := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, source, T, source_series_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact source_weight_cast q

theorem sink_cast (d : Fin 3) : PowerSeries.map castPoly (sink d) = D d := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, sink, D, sink_series_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact sink_weight_cast q

theorem tree_cast : PowerSeries.map castPoly tree = U := by
  apply PowerSeries.ext
  intro n
  simp [tree, U, KroneckerTreeLeafEnumerator.leafEnumerator,
    KroneckerFiniteMarkingPolynomial.profilePolynomial, castPoly]
  congr 1
  ext x
  simp

/-- Each named rational series is the image of an integer-polynomial series. -/
theorem integral_series (d : Fin 3) :
    T d ∈ Set.range (PowerSeries.map castPoly) ∧
    D d ∈ Set.range (PowerSeries.map castPoly) ∧
    U ∈ Set.range (PowerSeries.map castPoly) := by
  exact ⟨⟨source d, source_cast d⟩, ⟨sink d, sink_cast d⟩, ⟨tree, tree_cast⟩⟩

end KroneckerIntegerSeries

namespace KroneckerIntegerSeries
open KroneckerManuscriptQuiverDefinitions.ColoredBranch KroneckerMarkedRepresentationClasses
open KroneckerBranchClassWeights KroneckerActualBranchSeries
open KroneckerManuscriptBranchCounting
attribute [local instance] Classical.propDecidable

/-- Definition 7.46(1). Source-rooted branches on arbitrary finite carriers. -/
def srcSeries (d : Fin 3) : PowerSeries IntLeafPoly := PowerSeries.mk fun n => by
  let : Fintype (SourceBranchesAt n d) := Fintype.ofEquiv _ (sourceBranchEquiv n d).symm
  exact ∑ p : SourceBranchesAt n d, branchClassWeight (1 : IntLeafPoly) MvPolynomial.X d IsSource p.val

/-- Definition 7.46(2). The adjoined parent is excluded from the source count. -/
def snkSeries (d : Fin 3) : PowerSeries IntLeafPoly := PowerSeries.mk fun n => by
  let : Fintype (SinkBranchesAt n d) := Fintype.ofEquiv _ (sinkBranchEquiv n d).symm
  exact ∑ p : SinkBranchesAt n d, branchClassWeight (1 : IntLeafPoly) MvPolynomial.X d IsSink p.val

/-- Definition 7.46(3). Count the sink leaves of each color in each tree class. -/
def treeSeries : PowerSeries IntLeafPoly := PowerSeries.mk fun n => by
  let : Fintype (TreeIsomClass n) := Fintype.ofEquiv _ (treeClassEquiv n)
  exact ∑ p : TreeIsomClass n, MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm (leafCounts n p)) (1 : ℤ)

/-- Definition 7.46(1). Labelling the vertices preserves each source-branch coefficient. -/
theorem srcSeries_eq (d : Fin 3) : srcSeries d = source d := by
  apply PowerSeries.ext
  intro n
  let : Fintype (SourceBranchesAt n d) := Fintype.ofEquiv _ (sourceBranchEquiv n d).symm
  rw [srcSeries,PowerSeries.coeff_mk,source,source_series_coeff]
  exact Fintype.sum_equiv (sourceBranchEquiv n d) _ _
    (fun p => (sourceBranchEquiv_weight _ _ p).symm)

/-- Definition 7.46(2). Labelling the vertices preserves each sink-branch coefficient. -/
theorem snkSeries_eq (d : Fin 3) : snkSeries d = sink d := by
  apply PowerSeries.ext
  intro n
  let : Fintype (SinkBranchesAt n d) := Fintype.ofEquiv _ (sinkBranchEquiv n d).symm
  rw [snkSeries,PowerSeries.coeff_mk,sink,sink_series_coeff]
  exact Fintype.sum_equiv (sinkBranchEquiv n d) _ _
    (fun p => (sinkBranchEquiv_weight _ _ p).symm)

/-- Definition 7.46(3). Labelling the vertices preserves each tree coefficient. -/
theorem treeSeries_eq : treeSeries = tree := by
  apply PowerSeries.ext
  intro n
  let : Fintype (TreeIsomClass n) := Fintype.ofEquiv _ (treeClassEquiv n)
  rw [treeSeries,tree,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
  symm
  apply Fintype.sum_equiv (treeClassEquiv n)
  intro q
  rw [treeClassEquiv_leaves]

/-- Lemmas 7.47(4) and 7.48. Coefficient extension sends the three sums on
arbitrary carriers to the series used in the recursion and derivative. -/
theorem manuscript_series (d : Fin 3) :
    PowerSeries.map castPoly (srcSeries d) = T d ∧
    PowerSeries.map castPoly (snkSeries d) = D d ∧
    PowerSeries.map castPoly treeSeries = U := by
  rw [srcSeries_eq,snkSeries_eq,treeSeries_eq]
  exact ⟨source_cast d,sink_cast d,tree_cast⟩

/-- Lemma 7.48 (`lem:branch-series`, p. 129), Claim 2. The partial derivative of
the integer tree series with respect to y_d is the source-branch series of color d. -/
theorem treeSeries_pderiv (d : Fin 3) :
    PowerSeries.mk (fun n => MvPolynomial.pderiv d (PowerSeries.coeff n treeSeries)) =
      srcSeries d := by
  have hcast : Function.Injective (Int.castRingHom ℚ) := by
    intro a b h
    change (a : ℚ) = (b : ℚ) at h
    exact_mod_cast h
  have hinj : Function.Injective castPoly :=
    MvPolynomial.map_injective (Int.castRingHom ℚ) hcast
  obtain ⟨hs, _, ht⟩ := manuscript_series d
  apply PowerSeries.map_injective castPoly hinj
  rw [hs, ← leaf_derivative, ← ht]
  apply PowerSeries.ext
  intro n
  simp only [leafDerivative, PowerSeries.coeff_mk, PowerSeries.coeff_map, castPoly,
    MvPolynomial.pderiv_map]

end KroneckerIntegerSeries
