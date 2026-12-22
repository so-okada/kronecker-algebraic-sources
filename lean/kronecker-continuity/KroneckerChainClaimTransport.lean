import KroneckerFiniteStableChainFamily
import KroneckerLatestPDFClaims
import KroneckerZeroSumTransport
import KroneckerManuscriptGluingStability
import KroneckerManuscriptCurrentNotation
import KroneckerManuscriptSlotBounds
import KroneckerManuscriptExplicitNotation

/-!
# Transport of markings along a chain

Manuscript references include Lemma 7.57, Lemma 7.65, Lemma 7.66.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
namespace KroneckerChainClaimTransport
attribute [local instance] Classical.propDecidable
open KroneckerChainIncidence KroneckerManuscriptQuiverDefinitions
open KroneckerManuscriptCurrentNotation KroneckerManuscriptFlowFamily
open KroneckerChainLatticeParameters KroneckerChainFlowWeights
open KroneckerChainStabilityCriterion KroneckerIncidenceDivergence
open KroneckerChainBlockProducts KroneckerChainBlockNeighbors
open KroneckerChainPortColors KroneckerChainLocalSlotClasses KroneckerManuscriptMarkedCounts
open KroneckerReflectedSingleSlotCounts KroneckerReflectedPairSlotCounts

/-- Definition 7.54. The source-trivalent chain with n+1 connectors, in the incidence model. -/
@[reducible] def sourceTrivChain (n : ℕ) : Graph.SourceTrivalentTree where
  Source := Connector n
  Sink := Block n
  incidence := @incidence n
  tree := KroneckerChainSkeletonTree.chain_tree n
  source_degree i := by simpa only [Nat.card_eq_fintype_card] using connector_degree i

/-- Lemma 7.57, Claim 4. A choice of colored blocks, attachment slots, colors and maps for the
chain. -/
structure ChainData (n : ℕ) where
  T : Block n → Graph.ColoredSourceTrivalentTree
  vertex : ∀ e : Edge (@incidence n), (T e.val.2).Q.1.Vert
  color : Edge (@incidence n) → Fin 3
  vacant : ∀ e, (vertex e,color e) ∈ (T e.val.2).Q.ColVacSlot (T e.val.2).bipartition
  map : ∀ e, ℂ →ₗ[ℂ] (T e.val.2).ZS.Space (vertex e)
  nonzero : ∀ e, map e ≠ 0

variable {n : ℕ}
/-- Lemma 7.57, Claim 4. The zero-sum gluing data for the specified chain attachments. -/
@[reducible] def glueData (D : ChainData n) : ZeroSumGlueData :=
  ⟨sourceTrivChain n,D.T,D.vertex,D.color,D.vacant,D.map,D.nonzero⟩

/-- Lemma 7.57(4), with k=n+2. The attachments and nonzero maps are arbitrary. -/
theorem chainFlow_stable (a : ℕ) (ha : 100000*(n+2) ≤ a)
    (f : Edge (@incidence n) → ℝ) (hf : f ∈ ChainFlow a (n+2)) (D : ChainData n)
    (hu : ∀ b, ((D.T b).ZS.SrcDim (D.T b).bipartition : ℝ) =
      sourceDimension ((a:ℝ)/((n:ℝ)+2)) f b)
    (ht : ∀ b, (D.T b).ZS.SnkDim (D.T b).bipartition =
      (D.T b).ZS.SrcDim (D.T b).bipartition + 1) :
    (glueData D).GlueKingStable := by
  change f ∈ Family a n at hf
  obtain ⟨C,rfl⟩ := hf
  let G := glueData D
  let x := (a:ℝ)/((n:ℝ)+2)
  have hx : 100000 ≤ x := by
    unfold x
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+2)).mpr
    exact_mod_cast ha
  apply G.stability_iff_coordinate_block.mpr
  refine (chain_stability_iff n x (extend C.l) (extend C.r) G.blocks G.attach
    G.block_positive_defect (fun b => ?_) (fun b => ?_)).mpr ?_
  · exact (D.T b).zs_dimensions.2.symm.trans
      ((ht b).trans (congrArg Nat.succ (D.T b).zs_dimensions.1))
  · exact (congrArg (fun m : ℕ => (m:ℝ)) (D.T b).zs_dimensions.1.symm).trans
      ((hu b).trans (sourceDimension_eq C b))
  · exact (flow_positive_iff (n:=n) x (extend C.l) (extend C.r)).mp
      (KroneckerManuscriptFlowFamily.positive C hx)

/-- Definition 7.64(1). The two-valent sinks for which the two adjacent connector colors coincide. -/
def SameColSnk (σ : ColorChoices n) := Finset.univ.filter
  (fun t : Fin n => σ t.castSucc 2 = σ t.succ 0)
/-- Definition 7.64(1). The two-valent sinks for which the two adjacent connector colors differ. -/
def DiffColSnk (σ : ColorChoices n) := Finset.univ.filter
  (fun t : Fin n => σ t.castSucc 2 ≠ σ t.succ 0)
def markOne (j : ℕ) := MarkCount j (fun _ : Fin 1 => 0)
def markEq (j : ℕ) := MarkCount j (fun _ : Fin 2 => 0)
def markNe (j : ℕ) := MarkCount j ![0,1]

private theorem leaf (d : Block n → ℕ) (σ : ColorChoices n)
    (j : Block n) (k : Connector n) (hj : ∀ i,incidence i j ↔ i=k) :
    Fintype.card (LocalClass d σ j) = markOne (d j) := by
  rw [leaf_local_class_card d σ j k hj, markOne, MarkCount_one_eq_P]
  exact P_color_independent _ (prescribed σ k j ((hj k).mpr rfl)) 0

/-- Lemma 7.66(3a). The two end leaves and the middle leaves give the first product. -/
theorem family_mark_product (d : Block n → ℕ) (σ : ColorChoices n) (hd : ∀ j, 0 < d j) :
    Fintype.card (FamilyClass d σ) =
      markOne (d (leftBlock n)) * markOne (d (rightBlock n)) *
      (∏ t : Connector n, markOne (d (middleBlock t))) *
      ((∏ t ∈ SameColSnk σ, markEq (d (internalBlock t))) *
       (∏ t ∈ DiffColSnk σ, markNe (d (internalBlock t)))) := by
  rw [family_class_card, chain_block_product, leaf d σ _ 0 left_incidence,
    leaf d σ _ (Fin.last n) right_incidence]
  apply congrArg₂ (· * ·)
  · refine congrArg₂ (· * ·) rfl ?_
    exact Finset.prod_congr rfl fun t _ => leaf d σ _ t (fun i => middle_incidence i t)
  · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun t : Fin n => σ t.castSucc 2 = σ t.succ 0)
      (fun t => Fintype.card (LocalClass d σ (internalBlock t)))]
    apply congrArg₂ (· * ·)
    · apply Finset.prod_congr rfl
      intro t ht
      have he := (Finset.mem_filter.mp ht).2
      rw [internal_local_class_card, he, markEq, MarkCount_two_eq_Qeq]
      exact Qeq_color_independent _ (hd _) (σ t.succ 0) 0
    · apply Finset.prod_congr rfl
      intro t ht
      rw [internal_local_class_card, markNe, MarkCount_two_eq_Qne]
      exact Qne_color_independent _ (hd _) (Finset.mem_filter.mp ht).2
        (by decide : (0 : Fin 3) ≠ 1)

end KroneckerChainClaimTransport

namespace KroneckerIntrinsicSkeletonIso
open Module SimpleGraph KroneckerReflectedSupportClasses KroneckerColoredIncidenceIso
open KroneckerChainIncidence KroneckerChainPortColors KroneckerChainSlotAssignments
open KroneckerChainRepresentativeIndependence KroneckerChainIntrinsicTransport
open KroneckerChainDeletionTransport KroneckerChainRecoveredSkeleton
open KroneckerIntrinsicBlockDeletion KroneckerRecoveredBlockComponents
open KroneckerDeletedConnectorGraph KroneckerActualSlotGluing
open KroneckerRetainedBlockSupport KroneckerGluedSupportGraph KroneckerBipartiteIncidence
open KroneckerIntrinsicDeletionTransport
variable {n : ℕ} {d : Block n → ℕ} {σ : ColorChoices n}
  (M : RepresentativeFamily d σ) (hd : ∀ j, 0 < d j)

/-- Both equalities of the recovery matching. The image is the entire component. -/
theorem recovery_matching (X : ColoredBlock)
    (e : ColoredIso (gluedRepresentative M).coloring X.coloring)
    (he : ∀ s, finrank ℂ (X.block.Space (e.source s)) =
      finrank ℂ ((gluedRepresentative M).block.Space s)) :
    (∀ i : KroneckerChainIncidence.Connector n, ∃ s : Connector X,
      inducedSkeletonIso M hd X e he (.inl i) = .inl s ∧ e.source (.inl i) = s.val) ∧
    (∀ j : Block n, ∃ c : Component X,
      inducedSkeletonIso M hd X e he (.inr j) = .inr c ∧
      (fun w : RemainingVertex (familyBlock M) =>
        e.graphIso (chainDeletionIso M hd w).val) '' {w | w.1 = j} =
      {v | ∃ u : {u // Survives X.block u}, u.val = v ∧
        (intrinsicDeletion X.block).connectedComponentMk u = c}) := by
  refine ⟨fun i => ⟨connectorEquiv e he (insertedConnectorEquiv M hd i),rfl,rfl⟩,
    fun j => ⟨componentEquiv e he (chainComponentEquiv M hd j),rfl,?_⟩⟩
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    change w.1 = j at hw
    refine ⟨deletionIso e he (chainDeletionIso M hd w),rfl,?_⟩
    exact congrArg (componentEquiv e he)
      ((chain_component_label M hd w).trans (congrArg (chainComponentEquiv M hd) hw))
  · rintro ⟨u,rfl,hu⟩
    obtain ⟨v,rfl⟩ := (deletionIso e he).surjective u
    obtain ⟨w,rfl⟩ := (chainDeletionIso M hd).surjective v
    exact ⟨w,(chainComponentEquiv M hd).injective
      ((chain_component_label M hd w).symm.trans ((componentEquiv e he).injective hu)),rfl⟩

end KroneckerIntrinsicSkeletonIso

namespace KroneckerLabeledChains
open Module KroneckerReflectedSupportClasses KroneckerColoredIncidenceIso
open KroneckerChainIncidence KroneckerChainPortColors KroneckerChainSlotAssignments
open KroneckerChainRepresentativeIndependence KroneckerChainIntrinsicTransport
open KroneckerChainDeletionTransport KroneckerChainRecoveredSkeleton
open KroneckerDeletedConnectorGraph KroneckerActualSlotGluing
open KroneckerChainRecoveredVertices KroneckerChainFixedLabelRecovery
open KroneckerFiniteChainInputs KroneckerChainLocalSlotClasses
variable {n a : ℕ} (X : ColoredBlock) (s : Connector n → X.block.Source)
  (V : Block n → Set (X.block.Source ⊕ X.block.Sink))

/-- The two prescribed images in the recovery matching, allowing any representatives. -/
def Matches (A : ChainInput n a) : Prop :=
  ∃ M : RepresentativeFamily (dimensions A.1) A.2.1, representedClass M = A.2.2 ∧
  ∃ e : ColoredIso (gluedRepresentative M).coloring X.coloring,
    (∀ u, finrank ℂ (X.block.Space (e.source u)) =
      finrank ℂ ((gluedRepresentative M).block.Space u)) ∧
    (∀ i, e.source (.inl i) = s i) ∧
    ∀ j, (fun w : RemainingVertex (familyBlock M) =>
      e.graphIso (chainDeletionIso M A.1.2.1 w).val) '' {w | w.1 = j} = V j

/-- Lemma 7.65(2). Even arbitrary prescribed images have at most one input. -/
theorem at_most_one_input (a : ℕ) :
    Set.Subsingleton {A : ChainInput n a | Matches X s V A} := by
  rintro ⟨d,σ,U⟩ ⟨M,hm,e,he,hi,hj⟩ ⟨d',τ,W⟩ ⟨N,hn,f,hf,hi',hj'⟩
  let g := e.trans f.symm
  have hg : ∀ u, finrank ℂ ((gluedRepresentative N).block.Space (g.source u)) =
      finrank ℂ ((gluedRepresentative M).block.Space u) := by
    intro u
    have h := hf (f.source.symm (e.source u))
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans (he u)
  have hc : ∀ i, recoveredConnectorEquiv M N d.2.1 d'.2.1 g hg i = i := by
    intro i
    have h : g.source (.inl i) = .inl i := by
      change f.source.symm (e.source (.inl i)) = _
      rw [hi i, ← hi' i, Equiv.symm_apply_apply]
    exact Sum.inl_injective ((chain_connector_natural M N d.2.1 d'.2.1 g hg i).trans h)
  have hb : ∀ j, chainBlockEquiv M N d.2.1 d'.2.1 g hg j = j := by
    intro j
    let t : (familyBlock M j).Sink := (0 : Fin (dimensions d j + 1))
    have h : Sum.inr (e.sink ⟨j,t⟩) ∈ V j := by
      rw [← hj j]
      exact ⟨⟨j,.inr t⟩,rfl,rfl⟩
    rw [← hj' j] at h
    obtain ⟨⟨l,x | z⟩,hl,hz⟩ := h
    · cases hz
    · have hs : f.sink ⟨l,z⟩ = e.sink ⟨j,t⟩ := Sum.inr_injective hz
      have ht : g.sink ⟨j,t⟩ = ⟨l,z⟩ := by
        change f.sink.symm (e.sink ⟨j,t⟩) = _
        rw [← hs, Equiv.symm_apply_apply]
      exact (congrArg Sigma.fst ((local_sink_natural M N d.2.1 d'.2.1 g hg j t).trans ht)).trans hl
  have hdim : d' = d := dimensions_injective n a (fixed_label_dimensions M N d.2.1 d'.2.1 g hg hb)
  subst d'
  have hcol : σ = τ := fixed_label_colors M N d.2.1 d.2.1 g hg hc hb
  subst τ
  have hclass : U = W := hm.symm.trans ((fixed_label_marked_classes M N d.2.1 g hg hc hb).trans hn)
  subst W
  rfl

end KroneckerLabeledChains
