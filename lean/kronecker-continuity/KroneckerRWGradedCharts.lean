import KroneckerRWFixedFamilies
import KroneckerRWFixedOrbits

/-! Pull the arrows back to the degree spaces of a fixed reference matrix.
The varying degree subspaces are identified by the local change of basis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TorusLocalization.FixedMatrices
open KroneckerAbelianCover KroneckerPublishedModuli KroneckerFiniteQuiverHom
open KroneckerFiniteSupportInducedQuiver KroneckerFiniteSupportStability
open KroneckerRingQuiverFamilies
attribute [local instance] Classical.decEq Classical.propDecidable
variable {Q : TypedQuiver} [Fintype Q.V] [Fintype Q.A]
    {w : Q.A → ℤ} {θ : Q.V → ℤ} {δ : Q.V → ℕ}
    (hd : ∃ v, 0 < δ v) (x : FixedMatrices Q w θ δ)

def index : Index Q w θ δ := Grading.stableIndex (Q := Q) (x.grade hd) x.val.property (x.normal hd)
def frame : Layout (x.index hd).val δ := Grading.basisLayout (Q := Q) (x.grade hd)

theorem frame_range (v : Q.V) (n : ℤ) :
    LinearMap.range ((x.frame hd).embed v n) = (x.grade hd).part v n :=
  Grading.placement_part (Q := Q) (x.grade hd) v n

variable (y : x.chart hd)

def moving : Layout (x.index hd).val δ :=
  fun v => (x.frame hd v).trans (x.basis hd y v)

def extract (v : Q.V) (n : ℤ) :
    Space (δ v) →ₗ[ℂ] Fibre (x.index hd).val v n :=
  ((x.frame hd).proj v n).comp (x.basis hd y v).symm.toLinearMap

theorem moving_mem (v : Q.V) (n : ℤ) (u : Fibre (x.index hd).val v n) :
    (x.moving hd y).embed v n u ∈ (y.val.grade hd).part v n := by
  apply x.basis_part hd y v n
  rw [← x.frame_range]
  exact ⟨u,rfl⟩

theorem moving_extract (v : Q.V) (n : ℤ) (u : Space (δ v))
    (hu : u ∈ (y.val.grade hd).part v n) :
    (x.moving hd y).embed v n (x.extract hd y v n u) = u := by
  have h := x.symm_part hd y v n u hu
  rw [← x.frame_range] at h
  obtain ⟨z,hz⟩ := h
  change x.basis hd y v ((x.frame hd).embed v n
    ((x.frame hd).proj v n ((x.basis hd y v).symm u))) = u
  rw [← hz, Layout.proj_embed,hz, LinearEquiv.apply_symm_apply]

def decode : Upstairs Q w (x.index hd).val where
  arrow e := (x.extract hd y (Q.target e.1) (e.2+w e.1)).comp
    ((y.val.rep.arrow e.1).comp ((x.moving hd y).embed (Q.source e.1) e.2))

def decodedPlacement : Placement y.val.rep (x.decode hd y) where
  coord := x.moving hd y
  arrow e n u := (x.moving_extract hd y (Q.target e) (n+w e) _
    ((y.val.grade hd).homogeneous e n _ (x.moving_mem hd y (Q.source e) n u))).symm

theorem decode_stable :
    FiniteSupportStable (x.index hd).val (fun p => θ p.1) (x.decode hd y) :=
  ((x.decodedPlacement hd y).stable_iff θ).mpr y.val.val.property

def supportRep :=
  restrictToSupport (cover Q w) (x.index hd).val (x.decode hd y)

def decodedFamily : St (upstairsDatum (x.index hd)) :=
  matrixOf (upstairsDatum (x.index hd)) (x.supportRep hd y)
    ((finiteSupportStable_iff_restrict (cover Q w) (x.index hd).val (fun p => θ p.1)
      (x.decode hd y)).mp (x.decode_stable hd y))

theorem decode_extend :
    extendFamily (x.index hd) (x.decodedFamily hd y) = x.decode hd y := by
  rw [extendFamily,decodedFamily,matrixOf_linear]
  exact extend_restrict (cover Q w) (x.index hd).val (x.decode hd y)

def localLift : UnionOfGrades Q w θ δ :=
  ⟨x.index hd, quotientMap (upstairsDatum (x.index hd)) (x.decodedFamily hd y)⟩

def toFixedPoint : ↥(fixed (base Q θ δ) w) :=
  ⟨quotientMap (base Q θ δ) x.val,x.property⟩

theorem project_localLift :
    toFixed Q w θ δ (x.localLift hd y) = y.val.toFixedPoint := by
  apply Subtype.ext
  change quotientMap (base Q θ δ) (forgetFamily (x.index hd) (x.decodedFamily hd y)) =
    quotientMap (base Q θ δ) y.val.val
  rw [orbit_iso]
  have h := forget_placement (x.index hd) (x.decodedFamily hd y)
  rw [x.decode_extend] at h
  obtain ⟨P⟩ := h
  exact ⟨P.baseIso (x.decodedPlacement hd y) ⟨fun _ => LinearEquiv.refl ℂ _,fun _ _ => rfl⟩⟩

end TorusLocalization.FixedMatrices
