import KingWalterSection
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The effective structure group and its division map on the stable relation.
No character of scalar weight one is required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Reineke.Bundle
open Topology KroneckerPublishedModuli KroneckerRingQuiverFamilies KroneckerKingCharacter
open KroneckerStableOrbitEuler KingWalterExperiment
open scoped Matrix.Norms.Elementwise

variable (D : Datum)

def diagonal : ℂˣ →* BasisChanges D where
  toFun := scalarDiagonal D.dimension
  map_one' := by
    funext v
    apply Units.ext
    rw [scalar_val D]
    simp
  map_mul' c d := by
    funext v
    apply Units.ext
    rw [Pi.mul_apply, Units.val_mul, scalar_val D, scalar_val D, scalar_val D,
      Matrix.smul_mul, Matrix.one_mul, smul_smul, Units.val_mul]

instance diagonal_normal : (diagonal D).range.Normal where
  conj_mem := by
    rintro _ ⟨c,rfl⟩ g
    refine ⟨c, ?_⟩
    have h : g * diagonal D c = diagonal D c * g := by
      change g * scalarDiagonal D.dimension c = scalarDiagonal D.dimension c * g
      funext v
      apply Units.ext
      rw [Pi.mul_apply, Pi.mul_apply, Units.val_mul, Units.val_mul, scalar_val D,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [h, mul_inv_cancel_right]

abbrev PG := BasisChanges D ⧸ (diagonal D).range
abbrev proj : BasisChanges D →* PG D := QuotientGroup.mk' _

def move (g : BasisChanges D) (M : Representatives D) : Representatives D :=
  KroneckerGaugeStableHomeomorphism.homeomorph D.source D.target D.dimension D.weight g M

theorem move_mul (g h : BasisChanges D) (M : Representatives D) :
    move D (g*h) M = move D g (move D h M) :=
  Subtype.ext (gauge_mul D.source D.target D.dimension g h M.val)

theorem move_one (M : Representatives D) : move D 1 M = M :=
  Subtype.ext (gauge_one D.source D.target D.dimension M.val)

theorem move_eq {g h : BasisChanges D} (he : proj D g = proj D h) (M : Representatives D) :
    move D g M = move D h M := by
  have hm : g⁻¹ * h ∈ (diagonal D).range := QuotientGroup.eq.mp he
  obtain ⟨c,hc⟩ := hm
  have hh : h = g * diagonal D c := by rw [hc, mul_inv_cancel_left]
  rw [hh, move_mul, show move D (diagonal D c) M = M from Subtype.ext (scalar_action D _ c)]

theorem unique_class (hz : Nonzero D) {g h : BasisChanges D} (M : Representatives D)
    (he : move D g M = move D h M) : proj D g = proj D h := by
  apply QuotientGroup.eq.mpr
  have hs : move D (g⁻¹*h) M = M := by
    rw [move_mul, ← he, ← move_mul, inv_mul_cancel, move_one]
  obtain ⟨c,hc⟩ := stabilizer_scalar D hz M (g⁻¹*h) (congrArg Subtype.val hs)
  exact ⟨c,hc.symm⟩

theorem onto : Function.Surjective (proj D) := QuotientGroup.mk_surjective

def act (k : PG D) := move D ((onto D k).choose)

theorem act_proj (g : BasisChanges D) (M : Representatives D) :
    act D (proj D g) M = move D g M :=
  move_eq D (onto D (proj D g)).choose_spec M

theorem act_mul (k l : PG D) (M : Representatives D) :
    act D (k*l) M = act D k (act D l M) := by
  obtain ⟨g,rfl⟩ := onto D k
  obtain ⟨h,rfl⟩ := onto D l
  rw [← map_mul, act_proj, act_proj, act_proj, move_mul]

theorem act_one (M : Representatives D) : act D 1 M = M := by
  rw [← map_one (proj D), act_proj, move_one]

theorem free (hz : Nonzero D) (M : Representatives D) :
    Function.Injective (fun k => act D k M) := by
  intro k l
  obtain ⟨g,rfl⟩ := onto D k
  obtain ⟨h,rfl⟩ := onto D l
  simp only [act_proj]
  exact unique_class D hz M

theorem continuous_act : Continuous (fun u : PG D × Representatives D => act D u.1 u.2) := by
  have hq : IsOpenQuotientMap (proj D) := QuotientGroup.isOpenQuotientMap_mk
  apply (hq.prodMap IsOpenQuotientMap.id).continuous_comp_iff.mp
  change Continuous (fun u : BasisChanges D × Representatives D => act D (proj D u.1) u.2)
  simp_rw [act_proj]
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  have hg (v : D.V) := (continuous_apply v).comp
    (continuous_fst : Continuous (Prod.fst : BasisChanges D × Representatives D → BasisChanges D))
  exact ((Units.continuous_val.comp (hg (D.target a))).matrix_mul
    ((continuous_apply a).comp (continuous_subtypeVal.comp continuous_snd))).matrix_mul
      (Units.continuous_val.comp (hg (D.source a)).inv)

def division (p : Matched D) : PG D := proj D (Classical.choose p.property)

theorem division_spec (p : Matched D) : act D (division D p) p.val.1 = p.val.2 := by
  rw [division, act_proj]
  exact Subtype.ext (Classical.choose_spec p.property)

theorem continuous_division (hz : Nonzero D) : Continuous (division D) := by
  apply (forgetLink_quotient D hz).continuous_iff.mpr
  choose g hv he using link_is_gauge D
  have hg : Continuous g := by
    apply continuous_pi
    intro v
    have hc : Continuous (fun u => (g u v).val) := by
      simp_rw [hv]
      exact (continuous_apply v).comp (continuous_subtypeVal.comp
        (continuous_snd.comp continuous_subtypeVal))
    refine Units.continuous_iff.mpr ⟨hc, ?_⟩
    have hd : Continuous (fun u => determinantUnit D.dimension ℂ (g u) v) :=
      Units.isEmbedding_val₀.continuous_iff.mpr hc.matrix_det
    apply ((Units.continuous_val.comp hd.inv).smul hc.matrix_adjugate).congr
    intro u
    change ((determinantUnit D.dimension ℂ (g u) v)⁻¹).val • (g u v).val.adjugate =
      (↑((g u v)⁻¹) : Matrix (Fin (D.dimension v)) (Fin (D.dimension v)) ℂ)
    rw [Matrix.coe_units_inv, Matrix.nonsing_inv_apply _ (Matrix.isUnits_det_units (g u v))]
    have hunit : determinantUnit D.dimension ℂ (g u) v = (Matrix.isUnits_det_units (g u v)).unit :=
      Units.ext rfl
    rw [hunit]
  have hp : Continuous (proj D) := QuotientGroup.continuous_mk
  apply (hp.comp hg).congr
  intro u
  apply free D hz u.val.1.val.1
  change act D (proj D (g u)) _ = act D (division D (forgetLink D u)) (forgetLink D u).val.1
  rw [division_spec, act_proj]
  exact Subtype.ext (he u)

end Reineke.Bundle
