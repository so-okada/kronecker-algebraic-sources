import KroneckerReinekeEulerTransfer
import KroneckerAlgebraicRelabel
import KroneckerDeckModuliTransport

/-!
# Algebraic deck transformations, Lemma 7.76(1)

We use the stable open in King's semi-invariant Proj (King 1994, §2,
Definition 2.1 and Proposition 3.1). It is covered by the positive-degree
principal charts on which all represented orbits are stable. We transport
the charts, their scheme structures, the projection on represented points,
and the structure maps to Spec ℂ. Strictly semistable points need not be absent.

The argument uses Mathlib's Proj.map and its affine chart formula.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open KroneckerPublishedModuli KingWalterExperiment
open Reineke.Coordinates

namespace Reineke.Relabel

/-- Lemma 7.76(1). A homogeneous positive-degree chart disjoint from the
image of every nonstable representation. -/
structure StableChart (D : Datum) where
  degree : ℕ
  pos : 0 < degree
  sectionElt : King.Ring D
  homogeneous : sectionElt ∈ King.grade D degree
  criterion : ∀ M : Ambient D,
    value (D := D) (sectionElt.val.coeff degree) M ≠ 0 → stableAt D M

/-- Definition 7.75(3). King's stable open, in homogeneous coordinates. -/
def stableOpen (D : Datum) : (King.scheme D).Opens :=
  ⨆ t : StableChart D, Proj.basicOpen (King.grade D) t.sectionElt

/-- Definition 7.75(3). The open subscheme carries the restricted structure sheaf. -/
def stableScheme (D : Datum) : Scheme := (stableOpen D).toScheme

def stableBase (D : Datum) : stableScheme D ⟶ King.Cpt :=
  (stableOpen D).ι ≫ King.base D

section
variable {A B : Type} [CommRing A] [CommRing B]
  {𝒜 : ℕ → AddSubgroup A} {ℬ : ℕ → AddSubgroup B} [GradedRing 𝒜] [GradedRing ℬ]
  (f : 𝒜 →+*ᵍ ℬ) (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)

private theorem proj_identity (u : 𝒜 →+*ᵍ 𝒜)
    (hu : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant 𝒜).map u)
    (h : u = GradedRingHom.id 𝒜) : Proj.map u hu = 𝟙 (Proj 𝒜) := by
  subst u
  rw [Proj.map_id]

private theorem proj_inverse (g : ℬ →+*ᵍ 𝒜)
    (hg : HomogeneousIdeal.irrelevant 𝒜 ≤ (HomogeneousIdeal.irrelevant ℬ).map g)
    (h : f.comp g = GradedRingHom.id ℬ) :
    Proj.map f hf ≫ Proj.map g hg = 𝟙 (Proj ℬ) := by
  rw [← Proj.map_comp]
  exact proj_identity _ _ h

variable (c : ℂ →+* 𝒜 0) (d : ℂ →+* ℬ 0)
  (hc : ∀ z : ℂ, f (c z : A) = (d z : B))

include hc in
private theorem chart_scalars (r : A) :
    (CommRingCat.ofHom c ≫ CommRingCat.ofHom (fromZeroRingHom 𝒜 (.powers r))) ≫
      CommRingCat.ofHom (Away.map f r) =
    CommRingCat.ofHom d ≫ CommRingCat.ofHom (fromZeroRingHom ℬ (.powers (f r))) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  change Away.map f r (HomogeneousLocalization.mk ⟨0, c z, 1, one_mem _⟩) =
    HomogeneousLocalization.mk ⟨0, d z, 1, one_mem _⟩
  unfold Away.map
  rw [HomogeneousLocalization.map_mk]
  apply congrArg HomogeneousLocalization.mk
  exact NumDenSameDeg.ext _ rfl (hc z) (map_one f)

include hc in
private theorem proj_scalars : Proj.map f hf ≫ King.baseMap 𝒜 c = King.baseMap ℬ d := by
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun s => ?_
  simp only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f,
    Proj.awayι_comp_map_assoc f hf s.1.2 _ s.2.2]
  unfold King.baseMap
  rw [Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, chart_scalars f c d hc]
end

namespace Change
variable {D E : Datum} (e : Change D E)

def proj : King.scheme E ⟶ King.scheme D := Proj.map e.graded e.irrelevant

set_option maxHeartbeats 12000000 in
theorem proj_cancel : e.proj ≫ e.symm.proj = 𝟙 (King.scheme E) := by
  have he : e.graded.comp e.symm.graded = GradedRingHom.id (King.grade E) :=
    GradedRingHom.ext fun x => e.cancel_symm x
  exact @proj_inverse (King.Ring D) (King.Ring E)
    (inferInstanceAs (CommRing (King.Ring D))) (inferInstanceAs (CommRing (King.Ring E)))
    (King.grade D) (King.grade E)
    (inferInstanceAs (GradedRing (King.grade D))) (inferInstanceAs (GradedRing (King.grade E)))
    e.graded e.irrelevant e.symm.graded e.symm.irrelevant he

/-- Lemma 7.76(1) on the full semi-invariant Proj, including strictly semistable points. -/
def projIso : King.scheme E ≅ King.scheme D where
  hom := e.proj
  inv := e.symm.proj
  hom_inv_id := e.proj_cancel
  inv_hom_id := e.symm.proj_cancel

set_option maxHeartbeats 12000000 in
theorem proj_over : e.proj ≫ King.base D = King.base E :=
  @proj_scalars (King.Ring D) (King.Ring E)
    (inferInstanceAs (CommRing (King.Ring D))) (inferInstanceAs (CommRing (King.Ring E)))
    (King.grade D) (King.grade E)
    (inferInstanceAs (GradedRing (King.grade D))) (inferInstanceAs (GradedRing (King.grade E)))
    e.graded e.irrelevant (King.scalars D) (King.scalars E) e.scalar

def chart (t : StableChart D) : StableChart E where
  degree := t.degree
  pos := t.pos
  sectionElt := e.graded t.sectionElt
  homogeneous := e.graded.map_mem t.homogeneous
  criterion M h := by
    apply (e.stable M).mp
    apply t.criterion
    change value (D := E) ((t.sectionElt.val.map e.rename).coeff t.degree) M ≠ 0 at h
    rwa [Polynomial.coeff_map, e.value_rename] at h

theorem maps_open : stableOpen E ≤ e.proj ⁻¹ᵁ stableOpen D := by
  apply iSup_le
  intro t
  have h := Scheme.Hom.preimage_mono e.proj
    (show Proj.basicOpen (King.grade D) (e.symm.chart t).sectionElt ≤ stableOpen D from
      le_iSup (fun u : StableChart D => Proj.basicOpen (King.grade D) u.sectionElt)
        (e.symm.chart t))
  change Proj.basicOpen (King.grade E) (e.graded (e.symm.graded t.sectionElt)) ≤ _ at h
  rw [e.cancel_symm] at h
  exact h

def restrict : stableScheme E ⟶ stableScheme D :=
  e.proj.resLE (stableOpen D) (stableOpen E) e.maps_open

@[reassoc] theorem restrict_ι : e.restrict ≫ (stableOpen D).ι = (stableOpen E).ι ≫ e.proj :=
  Scheme.Hom.resLE_comp_ι _ _

theorem restrict_cancel : e.restrict ≫ e.symm.restrict = 𝟙 (stableScheme E) := by
  apply (cancel_mono (stableOpen E).ι).mp
  rw [Category.assoc, restrict_ι, restrict_ι_assoc, proj_cancel, Category.comp_id,
    Category.id_comp]

/-- Lemma 7.76(1) for finite weighted quivers. Both arrows are scheme morphisms. -/
def stableIso : stableScheme E ≅ stableScheme D where
  hom := e.restrict
  inv := e.symm.restrict
  hom_inv_id := e.restrict_cancel
  inv_hom_id := e.symm.restrict_cancel

theorem stable_over : e.stableIso.hom ≫ stableBase D = stableBase E := by
  change e.restrict ≫ (stableOpen D).ι ≫ King.base D = (stableOpen E).ι ≫ King.base E
  rw [restrict_ι_assoc, proj_over]

def matrix (M : Matrices E) : Matrices D := ⟨e.repMap M.val, (e.stable M.val).mpr M.property⟩

theorem eval_grade (M : Matrices E) {n : ℕ} {r : King.Ring D} (hr : r ∈ King.grade D n) :
    King.eval M (e.graded r) = King.eval (e.matrix M) r := by
  have he := King.recover (e.graded.map_mem hr)
  have hd := King.recover hr
  calc
    _ = King.eval M (King.homogeneous (King.extract (e.graded r) n)) := congrArg _ he.symm
    _ = King.eval (e.matrix M) (King.homogeneous (King.extract r n)) := by
      rw [King.eval_form, King.eval_form]
      change value (D := E) ((r.val.map e.rename).coeff n) M.val =
        value (D := D) (r.val.coeff n) (e.repMap M.val)
      rw [Polynomial.coeff_map, e.value_rename]
    _ = _ := congrArg _ hd

/-- The map on homogeneous primes takes evaluation at M to evaluation at the relabeled M. -/
theorem point_eq (M : Matrices E) (h : King.Visible M) (k : King.Visible (e.matrix M)) :
    e.proj (King.point M h) = King.point (e.matrix M) k := by
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext'
  intro i r hr
  change e.graded r ∈ (King.point M h).asHomogeneousIdeal ↔
    r ∈ (King.point (e.matrix M) k).asHomogeneousIdeal
  have h₁ : e.graded r ∈ (King.point M h).asHomogeneousIdeal ↔ King.eval M (e.graded r) = 0 :=
    King.vanishes M h (e.graded.map_mem hr)
  rw [h₁, King.vanishes _ k hr, e.eval_grade M hr]

/-- Compatibility with the morphisms Spec ℂ → Proj used by the analytic construction. -/
theorem evaluation (M : Matrices E) (h : King.Visible M) (k : King.Visible (e.matrix M)) :
    King.morphism M h ≫ e.proj = King.morphism (e.matrix M) k := by
  let x : ProjPoints.Points D :=
    ⟨King.morphism M h ≫ e.proj, by rw [Category.assoc, e.proj_over, King.over_complex]⟩
  let y : ProjPoints.Points D := ⟨King.morphism (e.matrix M) k, King.over_complex _ _⟩
  have he : x = y := ProjPoints.forget_injective D (Subtype.ext (e.point_eq M h k))
  exact congrArg (fun z : ProjPoints.Points D => z.hom) he

/-- On the stable complex points of the Reineke comparison, composition with the
scheme morphism is evaluation after relabeling the matrices. -/
theorem presentation_eval (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (kz : Nonzero E) (ka : Acyclic E) (kb : Balanced E) (M : Matrices E) :
    (ProjPoints.pointOf ((ProjPoints.presentation kz ka kb).project M)).hom ≫ e.proj =
      (ProjPoints.pointOf ((ProjPoints.presentation hz ha hb).project (e.matrix M))).hom := by
  rw [ProjPoints.evaluation, ProjPoints.evaluation]
  exact e.evaluation M (Expansion.visible kz kb M) (Expansion.visible hz hb (e.matrix M))

/-- The ambient Proj morphism sends every stable complex point to a stable
complex point. Applying this to the inverse gives the converse. -/
theorem maps_stable_points (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (kz : Nonzero E) (ka : Acyclic E) (kb : Balanced E) (x : ProjPoints.stablePoints E) :
    ∃ y : ProjPoints.stablePoints D,
      (ProjPoints.pointOf x).hom ≫ e.proj = (ProjPoints.pointOf y).hom := by
  obtain ⟨M,rfl⟩ := (ProjPoints.presentation kz ka kb).quotient.surjective x
  exact ⟨_, e.presentation_eval hz ha hb kz ka kb M⟩

end Change
end Reineke.Relabel

namespace KroneckerDeckModuliTransport
open Reineke.Relabel KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerManuscriptCoverClasses KroneckerManuscriptCoverStableCoordinates
open KroneckerUniversalCoverOrbitTransport KroneckerArbitraryCoverLocalization
open KroneckerFiniteSupportDeckRepresentationTransport KroneckerQuiverSupportEulerTransport
open KroneckerFiniteSupportInducedQuiver KroneckerFiniteSupportStability
open KroneckerManuscriptBipartiteStability
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Q : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal)

def finiteDatum (d : Q.Vert →₀ ℕ) (θ : Q.Vert → ℤ) : Datum where
  V := SupportVertex d
  A := (supportQuiver Q.toTyped d).A
  vertices := Fintype.ofFinset d.support (fun _ => Iff.rfl)
  arrows := supportArrows p hp d
  source := (supportQuiver Q.toTyped d).source
  target := (supportQuiver Q.toTyped d).target
  dimension := supportDimension d
  weight := supportCharacter d θ

def supportChange (f : Q.Iso Q) (d : Q.Vert →₀ ℕ) (θ : Q.Vert → ℤ) :
    Change (finiteDatum p hp (pullDimension f d) (fun v => θ (f.vertexEquiv v)))
      (finiteDatum p hp d θ) :=
  ofIso (supportQuiverIso f d) (fun v => (pullDimension_apply f d v.val).symm) (fun _ => rfl)

/-- Definition 7.75(3). The finite support datum for the specified covering dimension. -/
def deckDatum (a b : ℕ) (d : DimVecFin Q) :=
  finiteDatum p hp (vector d) (negativeVertexWeight (bipartition p) a b)

def deckChange (a b : ℕ) (δ : Quiver.Deck p.toHom) (d : DimVecFin Q) :
    Change (deckDatum p hp a b (deckAction p δ d)) (deckDatum p hp a b d) := by
  have h := supportChange p hp δ.iso.symm (vector d) (negativeVertexWeight (bipartition p) a b)
  have he : (fun v => negativeVertexWeight (bipartition p) a b (δ.iso.symm.vertexEquiv v)) =
      negativeVertexWeight (bipartition p) a b := deck_character p a b δ
  rw [deck_vector p δ d, he] at h
  exact h

/-- Lemma 7.76, Claim 1. Relabeling by δ induces an isomorphism of stable open subschemes. -/
def deckIso (a b : ℕ) (δ : Quiver.Deck p.toHom) (d : DimVecFin Q) :
    stableScheme (deckDatum p hp a b d) ≅ stableScheme (deckDatum p hp a b (deckAction p δ d)) :=
  (deckChange p hp a b δ d).stableIso

/-- Lemma 7.76, Claim 1. The algebraic isomorphism respects the complex structure maps. -/
theorem deckIso_over (a b : ℕ) (δ : Quiver.Deck p.toHom) (d : DimVecFin Q) :
    (deckIso p hp a b δ d).hom ≫ stableBase (deckDatum p hp a b (deckAction p δ d)) =
      stableBase (deckDatum p hp a b d) :=
  (deckChange p hp a b δ d).stable_over

open KroneckerOrdinarySingularEuler

/-- Lemma 7.76, Claim 3. Finite homology follows from the realization
theorem applied to the finite support datum. -/
theorem deck_euler_eq (a b : ℕ) (δ : Quiver.Deck p.toHom) (d : DimVecFin Q) :
    ∃ (h : Admissible (moduli p hp a b d))
      (k : Admissible (moduli p hp a b (deckAction p δ d))),
    ordinaryEuler (moduli p hp a b d) h =
      ordinaryEuler (moduli p hp a b (deckAction p δ d)) k := by
  have h : Admissible (moduli p hp a b d) :=
    Reineke.Coordinates.canonical_finite (deckDatum p hp a b d)
  exact ⟨h, _, deck_euler p hp a b δ d h⟩

end KroneckerDeckModuliTransport
