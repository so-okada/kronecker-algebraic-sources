import KroneckerReinekeWeilStableBundle
import KroneckerStableOrbitHomeomorphism
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# Relabeling the graded algebra in Lemma 7.76, Claim 1

The matrix and gauge equivalences come from KroneckerStableOrbitHomeomorphism.
The action is the one used in King's semi-invariant construction (§2 of King,
1994). The arrow entries are permuted contravariantly to representation spaces.
The grading variable and the complex scalars are fixed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000

namespace Reineke.Relabel
open KroneckerPublishedModuli KroneckerPublishedIndivisibility KroneckerKingCharacter
open KroneckerRingQuiverFamilies KroneckerFiniteSupportDeckRepresentationTransport
open KroneckerWeightedQuiverCoordinateEquivalence KroneckerWeightedQuiverFamilyEquivalence
open KroneckerWeightedGaugeGroupEquivalence KroneckerWeightedGaugeActionTransport
open KroneckerStableCoordinateHomeomorphism KroneckerAbelianCover
open Reineke.Coordinates KingWalterExperiment

abbrev quiver (D : Datum) : TypedQuiver := ⟨D.V, D.A, D.source, D.target⟩

/-- Lemma 7.76(1). A coordinate permutation, its representation pullback and
the associated change of bases, preserving the character and stability. -/
structure Change (D E : Datum) where
  vars : Entry D ≃ Entry E
  repMap : Ambient E ≃ Ambient D
  groupMap : Gauge E.dimension ℂ ≃* Gauge D.dimension ℂ
  coord : ∀ M k, entries (D := E) M (vars k) = entries (D := D) (repMap M) k
  action : ∀ g M, repMap (gauge E.source E.target E.dimension g M) =
    gauge D.source D.target D.dimension (groupMap g) (repMap M)
  charEq : ∀ g n, factor (D := D) (groupMap g) n = factor (D := E) g n
  stable : ∀ M, stableAt D (repMap M) ↔ stableAt E M

variable {D E : Datum}

section
variable (f : TypedQuiverIso (quiver D) (quiver E))
  (hd : ∀ v, E.dimension (f.vertexEquiv v) = D.dimension v)
  (hw : ∀ v, E.weight (f.vertexEquiv v) = D.weight v)

include hd in
theorem det_eq (g : Gauge E.dimension ℂ) (v : D.V) :
    determinantUnit D.dimension ℂ (gaugeMulEquiv f D.dimension E.dimension hd ℂ g) v =
      determinantUnit E.dimension ℂ g (f.vertexEquiv v) := by
  apply Units.ext
  exact Matrix.det_submatrix_equiv_self (vertexIndex f D.dimension E.dimension hd v)
    (g (f.vertexEquiv v)).val

include hd hw in
theorem factor_eq (g : Gauge E.dimension ℂ) (n : ℕ) :
    factor (D := D) (gaugeMulEquiv f D.dimension E.dimension hd ℂ g) n =
      factor (D := E) g n := by
  unfold factor
  apply congrArg (fun z : ℂˣ => z ^ n)
  change (∏ v : D.V, determinantUnit D.dimension ℂ
    (gaugeMulEquiv f D.dimension E.dimension hd ℂ g) v ^ kingWeight D v) =
    ∏ v : E.V, determinantUnit E.dimension ℂ g v ^ kingWeight E v
  rw [← f.vertexEquiv.prod_comp (fun v => determinantUnit E.dimension ℂ g v ^ kingWeight E v)]
  apply Finset.prod_congr rfl
  intro v _
  rw [det_eq f hd g v, kingWeight, kingWeight, hw]

/-- Lemma 7.76(1) for an arbitrary finite quiver with transported dimensions and weights. -/
def ofIso (f : TypedQuiverIso (quiver D) (quiver E))
    (hd : ∀ v, E.dimension (f.vertexEquiv v) = D.dimension v)
    (hw : ∀ v, E.weight (f.vertexEquiv v) = D.weight v) : Change D E where
  vars := coordinateEquiv f D.dimension E.dimension hd
  repMap := familyEquiv f D.dimension E.dimension hd ℂ
  groupMap := gaugeMulEquiv f D.dimension E.dimension hd ℂ
  coord := by rintro M ⟨a,i,j⟩; rfl
  action := gauge_transport f D.dimension E.dimension hd
  charEq := factor_eq f hd hw
  stable := by
    let _ : Fintype (quiver D).V := D.vertices
    let _ : Fintype (quiver E).V := E.vertices
    let _ : Fintype (quiver D).A := D.arrows
    let _ : Fintype (quiver E).A := E.arrows
    intro M
    have h := weighted_stable_iff f D.dimension
      (Finsupp.equivFunOnFinite.symm E.dimension) hd E.weight M
    rw [funext hw] at h
    exact h
end

namespace Change
variable (e : Change D E)

def symm : Change E D where
  vars := e.vars.symm
  repMap := e.repMap.symm
  groupMap := e.groupMap.symm
  coord M k := by
    simpa using (e.coord (e.repMap.symm M) (e.vars.symm k)).symm
  action g M := by
    apply e.repMap.injective
    rw [Equiv.apply_symm_apply, e.action, MulEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  charEq g n := by simpa using (e.charEq (e.groupMap.symm g) n).symm
  stable M := by simpa using (e.stable (e.repMap.symm M)).symm

theorem symm_symm : e.symm.symm = e := by cases e; rfl

def rename : King.Poly D →+* King.Poly E :=
  (MvPolynomial.rename e.vars).toRingHom

theorem value_rename (p : King.Poly D) (M : Ambient E) :
    value (D := E) (e.rename p) M = value (D := D) p (e.repMap M) := by
  unfold value
  change MvPolynomial.eval _ (MvPolynomial.rename e.vars p) = _
  rw [MvPolynomial.eval_rename]
  exact congrArg (fun u => MvPolynomial.eval u p) (funext (e.coord M))

def push : King.Ring D →+* King.Ring E where
  toFun p := ⟨p.val.map e.rename, by
    intro n g M
    rw [Polynomial.coeff_map, e.value_rename, e.value_rename, e.action,
        p.property n (e.groupMap g), e.charEq]⟩
  map_zero' := Subtype.ext (map_zero (Polynomial.mapRingHom e.rename))
  map_one' := Subtype.ext (map_one (Polynomial.mapRingHom e.rename))
  map_add' p q := Subtype.ext (map_add (Polynomial.mapRingHom e.rename) p.val q.val)
  map_mul' p q := Subtype.ext (map_mul (Polynomial.mapRingHom e.rename) p.val q.val)

/-- Lemma 7.76(1). The graded map on semi-invariants for the specified relabeling. -/
def graded : King.grade D →+*ᵍ King.grade E where
  toRingHom := e.push
  map_mem := by
    intro n p hp i hi
    change (p.val.map e.rename).coeff i = 0
    rw [Polynomial.coeff_map, hp i hi, map_zero]

theorem cancel (p : King.Ring D) : e.symm.graded (e.graded p) = p := by
  apply Subtype.ext
  change (p.val.map e.rename).map e.symm.rename = p.val
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [Polynomial.coeff_map, Polynomial.coeff_map]
  exact (MvPolynomial.renameEquiv ℂ e.vars).symm_apply_apply _

theorem scalar (z : ℂ) :
    e.graded (algebraMap ℂ (King.Ring D) z) = algebraMap ℂ (King.Ring E) z := by
  apply Subtype.ext
  change Polynomial.map e.rename (Polynomial.C (MvPolynomial.C z)) =
    Polynomial.C (MvPolynomial.C z)
  rw [Polynomial.map_C]
  exact congrArg Polynomial.C (MvPolynomial.rename_C e.vars z)

theorem cancel_symm (x : King.Ring E) : e.graded (e.symm.graded x) = x := by
  have h := e.symm.cancel x
  rw [e.symm_symm] at h
  exact h

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

/-- A graded section lifts the irrelevant ideal along a split surjection. -/
private theorem irrelevant_le_map_of_section {A B σ τ ι : Type*}
    [Semiring A] [Semiring B] [SetLike σ A] [SetLike τ B]
    [AddSubmonoidClass σ A] [AddSubmonoidClass τ B]
    [DecidableEq ι] [AddCommMonoid ι] [PartialOrder ι] [CanonicallyOrderedAdd ι]
    {𝒜 : ι → σ} {ℬ : ι → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜) (hfg : ∀ x : B, f (g x) = x) :
    HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
  have hg : (HomogeneousIdeal.irrelevant ℬ).map g ≤ HomogeneousIdeal.irrelevant 𝒜 := by
    apply (HomogeneousIdeal.map_le_iff_le_comap g).mpr
    apply (HomogeneousIdeal.irrelevant_le ℬ).mpr
    intro i hi x hx
    exact HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi (g.map_mem (show x ∈ ℬ i from hx))
  have hcomp : f.comp g = GradedRingHom.id ℬ := GradedRingHom.ext hfg
  have le := HomogeneousIdeal.map_mono f hg
  rw [HomogeneousIdeal.map_map, hcomp, HomogeneousIdeal.map_id] at le
  exact le

theorem irrelevant : HomogeneousIdeal.irrelevant (King.grade E) ≤
    (HomogeneousIdeal.irrelevant (King.grade D)).map e.graded :=
  irrelevant_le_map_of_section (A := King.Ring D) (B := King.Ring E)
    (ι := ℕ) (𝒜 := King.grade D) (ℬ := King.grade E)
    e.graded e.symm.graded e.cancel_symm

end Change
end Reineke.Relabel
