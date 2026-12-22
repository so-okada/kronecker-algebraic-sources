import KroneckerRWPlacementStability
import KroneckerRWSheetComparison

/-! The map on the canonical topological orbit spaces induced by summing
the degree spaces at each vertex. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TorusLocalization
open KroneckerPublishedModuli KroneckerAbelianCover KroneckerFiniteQuiverHom
open KroneckerCanonicalStableOrbit KroneckerRingQuiverFamilies
open KroneckerFiniteSupportInducedQuiver KroneckerFiniteSupportIsomorphisms
open KroneckerFiniteSupportStability
attribute [local instance] Classical.decEq Classical.propDecidable

section
variable (D : Datum)

def matrixOf (R : Representation D.source D.target D.dimension) (h : Stable D.weight R) :
    St D :=
  ⟨(complexRepresentationEquiv _ _ _).symm R, by
    change Stable D.weight ((complexRepresentationEquiv D.source D.target D.dimension)
      ((complexRepresentationEquiv _ _ _).symm R))
    rwa [Equiv.apply_symm_apply]⟩

theorem matrixOf_linear (R : Representation D.source D.target D.dimension)
    (h : Stable D.weight R) : linear D (matrixOf D R h).val = R :=
  (complexRepresentationEquiv _ _ _).apply_symm_apply R

theorem orbit_iso (M N : St D) : quotientMap D M = quotientMap D N ↔
    Nonempty (Iso (linear D M.val) (linear D N.val)) :=
  (project_eq_iff _ _ _ _ M N).trans (complex_orbit_iff_iso _ _ _ M.val N.val)

theorem exists_family (x : canonical D) : ∃ M, quotientMap D M = x :=
  project_surjective D.source D.target D.dimension D.weight x

end

variable {Q : TypedQuiver} [Fintype Q.A] {θ : Q.V → ℤ}
  {δ : Q.V → ℕ} {w : Q.A → ℤ} (i : Index Q w θ δ)

abbrev upstairsDatum := gradedDatum Q w θ i.val

def extendFamily (M : St (upstairsDatum i)) : Upstairs Q w i.val :=
  extendByZero (cover Q w) i.val (linear (upstairsDatum i) M.val)

theorem restrict_family (M : St (upstairsDatum i)) :
    restrictToSupport (cover Q w) i.val (extendFamily i M) = linear (upstairsDatum i) M.val :=
  restrict_extend (cover Q w) i.val (linear (upstairsDatum i) M.val)

theorem extended_stable (M : St (upstairsDatum i)) :
    FiniteSupportStable i.val (fun p => θ p.1) (extendFamily i M) := by
  apply (finiteSupportStable_iff_restrict (cover Q w) i.val (fun p => θ p.1) _).mpr
  rw [restrict_family]
  exact M.property

theorem upstairs_iso (M N : St (upstairsDatum i)) :
    quotientMap (upstairsDatum i) M = quotientMap (upstairsDatum i) N ↔
      Nonempty (Iso (extendFamily i M) (extendFamily i N)) := by
  rw [orbit_iso, nonempty_iso_iff_restrict (cover Q w) i.val, restrict_family, restrict_family]

theorem family_exists (T : Upstairs Q w i.val) (h : FiniteSupportStable i.val
    (fun p => θ p.1) T) : ∃ M, extendFamily i M = T := by
  let R := restrictToSupport (cover Q w) i.val T
  have hR : Stable (upstairsDatum i).weight R :=
    (finiteSupportStable_iff_restrict (cover Q w) i.val (fun p => θ p.1) T).mp h
  refine ⟨matrixOf (upstairsDatum i) R hR, ?_⟩
  rw [extendFamily,matrixOf_linear]
  exact extend_restrict (cover Q w) i.val T

variable [Fintype Q.V]

def forgetFamily (M : St (upstairsDatum i)) : St (base Q θ δ) :=
  let F := layout i.val δ i.property.2.1
  matrixOf (base Q θ δ) (collapse F (extendFamily i M))
    (((projected F (extendFamily i M)).stable_iff θ).mp (extended_stable i M))

theorem forget_placement (M : St (upstairsDatum i)) :
    Nonempty (Placement (linear (base Q θ δ) (forgetFamily i M).val) (extendFamily i M)) := by
  unfold forgetFamily
  dsimp only
  rw [matrixOf_linear]
  exact ⟨projected _ _⟩

theorem forget_eq (M N : St (upstairsDatum i))
    (h : quotientMap (upstairsDatum i) M = quotientMap (upstairsDatum i) N) :
    quotientMap (base Q θ δ) (forgetFamily i M) = quotientMap (base Q θ δ) (forgetFamily i N) := by
  obtain ⟨f⟩ := (upstairs_iso i M N).mp h
  obtain ⟨P⟩ := forget_placement i M
  obtain ⟨H⟩ := forget_placement i N
  exact (orbit_iso _ _ _).mpr ⟨P.baseIso H f⟩

def forgetPoint : gradedSpace Q w θ i.val → canonical (base Q θ δ) :=
  Quotient.lift (fun M => quotientMap (base Q θ δ) (forgetFamily i M))
    (fun M N h => forget_eq i M N (Quotient.sound h))

theorem forget_project (M : St (upstairsDatum i)) :
    forgetPoint i (quotientMap (upstairsDatum i) M) =
      quotientMap (base Q θ δ) (forgetFamily i M) := rfl

theorem forget_fixed (x : gradedSpace Q w θ i.val) :
    forgetPoint i x ∈ fixed (base Q θ δ) w := by
  obtain ⟨M,rfl⟩ := exists_family (upstairsDatum i) x
  obtain ⟨P⟩ := forget_placement i M
  exact grading_fixed _ _ _ P.grading

end TorusLocalization
