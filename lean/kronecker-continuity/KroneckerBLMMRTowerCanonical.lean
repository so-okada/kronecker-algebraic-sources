import KroneckerBLMMRTowerOrbit
import KroneckerBLMMRTowerCentralIso
import KroneckerAllMPublishedDatum
import KingWalterSection

/-!
# The canonical moduli space at the start of the flag tower

Reindexing the complex arrow matrices identifies the two stable loci.
The zero cut imposes no restrictions on changes of bases, so the tower
projection presents the same gauge quotient. The local representative
theorem applies directly to this presentation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace BLMMRPrimitive.Flags.Tower
open KroneckerCanonicalKroneckerModuli (source target dimension character)
open KroneckerAllMPublishedDatum (datum)
open KroneckerPublishedModuli (Presentation canonical Nonzero)

variable {m : ℕ} {R : Finset Label}

private abbrev Tuples (m : ℕ) (R : Finset Label) :=
  Fin m → Matrix (Fin (size false R)) (Fin (size true R)) ℂ

private abbrev StableTuples (m : ℕ) (R : Finset Label) :=
  KroneckerStablePairFamilyEquivalence.StableMatrix m (size true R) (size false R)

private def orderedBlocks (m : ℕ) (R : Finset Label) : Blocks m R R ≃ₜ Tuples m R :=
  let p : ↥(part true R) ≃ Fin (size true R) := (part true R).equivFin
  let q : ↥(part false R) ≃ Fin (size false R) := (part false R).equivFin
  { toFun := fun A j => Matrix.of fun k i => A j (p.symm i) (q.symm k)
    invFun := fun M j i k => M j (q k) (p i)
    left_inv := by
      intro A
      funext j i k
      simp only [Matrix.of_apply, Equiv.symm_apply_apply]
    right_inv := by
      intro M
      funext j
      apply Matrix.ext
      intro k i
      simp only [Matrix.of_apply, Equiv.apply_symm_apply]
    continuous_toFun := by
      apply continuous_pi
      intro j
      apply continuous_matrix
      intro k i
      exact (continuous_apply (q.symm k)).comp
        ((continuous_apply (p.symm i)).comp (continuous_apply j))
    continuous_invFun := by
      apply continuous_pi
      intro j
      apply continuous_pi
      intro i
      apply continuous_pi
      intro k
      have h : Continuous (fun M : Tuples m R => M j) := continuous_apply j
      exact h.matrix_elem (q k) (p i) }

private theorem orderedBlocks_eq (A : Blocks m R R) :
    orderedBlocks m R A =
      KroneckerPairGaugeIsoDictionary.family m (size true R) (size false R) (centralPair A) := by
  funext j
  change orderedBlocks m R A j = LinearMap.toMatrix' (centralPair A j)
  apply Matrix.toLin'.injective
  simp only [Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (centralEquiv R true).surjective x
  rw [centralPair_apply]
  funext k
  let p : ↥(part true R) ≃ Fin (size true R) := (part true R).equivFin
  let q : ↥(part false R) ≃ Fin (size false R) := (part false R).equivFin
  change (∑ i : Fin (size true R), A j (p.symm i) (q.symm k) * y (p.symm i)) =
    arrowMap A j y (q.symm k)
  rw [arrowMap_apply]
  exact p.symm.sum_comp (fun i => A j i (q.symm k) * y i)

private def stableCoordinates (m : ℕ) (R : Finset Label) : Rep m R ≃ₜ StableTuples m R :=
  (orderedBlocks m R).subtype (p := fun A => CentralStable A)
    (q := fun M => KroneckerFiniteQuiverHom.Stable (character (size true R) (size false R))
      (KroneckerRingQuiverFamilies.toRepresentation (source m) (target m)
        (dimension (size true R) (size false R)) M)) (by
      intro A
      let P (M : Tuples m R) := KroneckerRingQuiverFamilies.toRepresentation
        (source m) (target m) (dimension (size true R) (size false R)) M
      have he := (congrArg P (orderedBlocks_eq A)).trans
        (KroneckerPairGaugeIsoDictionary.representation_family m (size true R)
          (size false R) (centralPair A))
      have hs := congrArg
        (KroneckerFiniteQuiverHom.Stable (character (size true R) (size false R))) he
      exact (central_stable_iff A).trans ⟨hs.mpr,hs.mp⟩)

private theorem stableCoordinates_orbit (A B : Rep m R) :
    KroneckerStableOrbitEuler.orbitRel (source m) (target m)
      (dimension (size true R) (size false R)) (character (size true R) (size false R))
      (stableCoordinates m R A) (stableCoordinates m R B) ↔ Related 0 A B := by
  change (∃ g : KroneckerRingQuiverFamilies.Gauge (dimension (size true R) (size false R)) ℂ,
    KroneckerRingQuiverFamilies.gauge (source m) (target m) (dimension (size true R) (size false R))
      g (orderedBlocks m R A.val) = orderedBlocks m R B.val) ↔ _
  rw [orderedBlocks_eq, orderedBlocks_eq]
  exact gauge_iff A B

def startPresentation (m : ℕ) (R : Finset Label) :
    Presentation (datum m (size true R) (size false R)) (Partial m R 0) where
  project := proj m R 0 ∘ (stableCoordinates m R).symm
  quotient := by
    have hq : Topology.IsQuotientMap (proj m R 0) := isQuotientMap_quotient_mk'
    exact hq.comp (stableCoordinates m R).symm.isQuotientMap
  fibers := by
    intro M N
    change proj m R 0 ((stableCoordinates m R).symm M) =
        proj m R 0 ((stableCoordinates m R).symm N) ↔
      KroneckerStableOrbitEuler.orbitRel (source m) (target m)
        (dimension (size true R) (size false R)) (character (size true R) (size false R)) M N
    rw [proj_eq, ← stableCoordinates_orbit]
    let P (a b : StableTuples m R) := KroneckerStableOrbitEuler.orbitRel (source m) (target m)
      (dimension (size true R) (size false R)) (character (size true R) (size false R)) a b
    have he := congrArg₂ P ((stableCoordinates m R).apply_symm_apply M)
      ((stableCoordinates m R).apply_symm_apply N)
    exact ⟨he.mp,he.mpr⟩

theorem start_homeomorph (m : ℕ) (R : Finset Label) :
    Nonempty (canonical (datum m (size true R) (size false R)) ≃ₜ Partial m R 0) :=
  ⟨(startPresentation m R).comparison⟩

theorem start_lifts (m : ℕ) (R : Finset Label) (hr : R.Nonempty) : Lifts m R 0 := by
  have hz : Nonzero (datum m (size true R) (size false R)) := by
    rw [KroneckerAllMPublishedDatum.nonzero_iff]
    have hp := Finset.card_pos.mpr hr
    rw [card_eq_sizes] at hp
    omega
  intro x
  obtain ⟨U,ho,hx,s,hs,hq⟩ :=
    KingWalterExperiment.local_representative _ hz (startPresentation m R) x
  exact ⟨U,ho,hx,(stableCoordinates m R).symm ∘ s,
    (stableCoordinates m R).symm.continuous.comp hs,hq⟩

end BLMMRPrimitive.Flags.Tower
end
