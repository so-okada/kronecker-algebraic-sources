import KroneckerRWWeightedCover
import KroneckerCitedGeometry

/-! Stable quotients of induced support quivers and their ordinary Euler
characteristics. The finite homology theorem is the King–Dimca realization
theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerAbelianCover KroneckerTypedQuiverMaps
open KroneckerFiniteSupportInducedQuiver KroneckerFullImageQuiverEmbedding
open KroneckerPublishedModuli KroneckerOrdinarySingularEuler
open KroneckerCanonicalSupportOrbit KroneckerPushedSupportTopology
attribute [local instance] Classical.decEq Classical.propDecidable

def chi (D : Datum) : ℤ :=
  ordinaryEuler (canonical D)
    (Classical.choice (KingDimcaExperiment.stable_quotient_realization D)).canonicalAdmissible

theorem chi_eq {D E : Datum} (e : canonical D ≃ₜ canonical E) : chi D = chi E :=
  KroneckerHomologyHomeomorphism.euler_eq e _ _

variable (Q : TypedQuiver) [Fintype Q.A] (w : Q.A → ℤ) (θ : Q.V → ℤ)

def gradedDatum (d : (cover Q w).V →₀ ℕ) : Datum where
  V := SupportVertex d
  A := (supportQuiver (cover Q w) d).A
  vertices := inferInstance
  arrows := finiteArrows (Q := Q) w d
  source := (supportQuiver (cover Q w) d).source
  target := (supportQuiver (cover Q w) d).target
  dimension := supportDimension d
  weight v := θ v.val.1

def gradedSpace (d : (cover Q w).V →₀ ℕ) : TopCat.{0} :=
  canonical (gradedDatum Q w θ d)

/-- Empty stable strata are omitted. All degrees here are integers. -/
def Index (δ : Q.V → ℕ) :=
  {d : (cover Q w).V →₀ ℕ //
    Normal d ∧ (∀ v, d.mapDomain Prod.fst v = δ v) ∧ Nonempty (gradedSpace Q w θ d)}

def term {δ : Q.V → ℕ} (i : Index Q w θ δ) : ℤ := chi (gradedDatum Q w θ i.val)

theorem nonempty_iff (d : (cover Q w).V →₀ ℕ) :
    Nonempty (gradedSpace Q w θ d) ↔
      ∃ R : KroneckerFiniteQuiverHom.Representation (cover Q w).source (cover Q w).target d,
        KroneckerFiniteSupportStability.FiniteSupportStable d (fun v => θ v.1) R := by
  let := finiteArrows (Q := Q) w d
  exact KroneckerCanonicalSupportOrbit.nonempty_iff (cover Q w) d (fun v => θ v.1)

def transport (T : TypedQuiver) [Fintype T.A] (z : T.A → ℤ) (η : T.V → ℤ)
    (f : QuiverMap (cover Q w) (cover T z)) (hv : Function.Injective f.vertex)
    (ha : Function.Injective f.arrow) (hf : FullOnImage f)
    (hθ : ∀ v, η (f.vertex v).1 = θ v.1) (d : (cover Q w).V →₀ ℕ) :
    gradedSpace T z η (d.mapDomain f.vertex) ≃ₜ gradedSpace Q w θ d := by
  letI : ∀ x, Fintype (supportQuiver (cover Q w) x).A := finiteArrows (Q := Q) w
  letI : ∀ x, Fintype (supportQuiver (cover T z) x).A := finiteArrows (Q := T) z
  have h := pushedHomeomorph f hv ha hf d (fun v => η v.1)
  have he : (fun v : (cover T z).V => η v.1) ∘ f.vertex = (fun v => θ v.1) :=
    funext hθ
  rw [he] at h
  exact h

def shiftHomeomorph (d : (cover Q w).V →₀ ℕ) (c : ℤ) :
    gradedSpace Q w θ (d.mapDomain (shift c)) ≃ₜ gradedSpace Q w θ d :=
  transport Q w θ Q w θ (translation (Q := Q) w c) (shift_inj c) (shift_inj c)
    (translation_full (Q := Q) w c) (fun _ => rfl) d

theorem shift_chi (d : (cover Q w).V →₀ ℕ) (c : ℤ) :
    chi (gradedDatum Q w θ (d.mapDomain (shift c))) = chi (gradedDatum Q w θ d) :=
  chi_eq (shiftHomeomorph Q w θ d c)

theorem stable_walk {d : (cover Q w).V →₀ ℕ}
    (h : Nonempty (gradedSpace Q w θ d)) (u v : SupportVertex d) :
    Nonempty (LabeledWalk (supportQuiver (cover Q w) d).source
      (supportQuiver (cover Q w) d).target u v) := by
  let : Fintype (supportQuiver (cover Q w) d).V := inferInstanceAs (Fintype (SupportVertex d))
  obtain ⟨R,hR⟩ := (nonempty_iff Q w θ d).mp h
  exact KroneckerStableSupportTypedConnectivity.finite_stable_walk_connected
    (supportQuiver (cover Q w) d) (supportDimension d)
    (restrictToSupport (cover Q w) d R) (fun x => θ x.val.1)
    ((KroneckerFiniteSupportStability.finiteSupportStable_iff_restrict
      (cover Q w) d (fun x => θ x.1) R).mp hR)
    (fun x => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp x.property)) u v

/-- Every vertex label conserved by arrows is constant on a stable support. -/
theorem constant_label {d : (cover Q w).V →₀ ℕ}
    (h : Nonempty (gradedSpace Q w θ d)) {C : Type} (label : (cover Q w).V → C)
    (hl : ∀ e, label ((cover Q w).source e) = label ((cover Q w).target e))
    (u v : SupportVertex d) : label u.val = label v.val := by
  obtain ⟨p⟩ := stable_walk Q w θ h u v
  induction p with
  | nil => rfl
  | forward e _ ih => exact (hl e.val).trans ih
  | backward e _ ih => exact (hl e.val).symm.trans ih

end TorusLocalization
