import KingWalterWeight
import KingWalterDiagonal

/-! Eliminating the central scalar in a stable isomorphism. The integer coefficients
come from weight indivisibility of the given datum. They are fixed for the whole
stable locus.

This argument for the stable comparison in §2.1 comes from the project's
King–Walter experiment. Its role in the proof is described in ../REINEKE.md. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace KingWalterExperiment
open KroneckerScopedModuli KroneckerRingQuiverFamilies KroneckerKingCharacter
open KroneckerStableOrbitEuler KingDimcaExperiment

theorem positive_vertex (D : Datum) (hz : Nonzero D) : ∃ v, 0 < D.dimension v := by
  by_contra! h
  exact hz (funext fun v => Nat.eq_zero_of_le_zero (h v))

def degree (D : Datum) (α : D.V → ℤ) : ℤ := ∑ v, (D.dimension v : ℤ) * α v

theorem degree_one (D : Datum) (hz : Nonzero D) (hb : Balanced D) (hi : Indivisible D) :
    ∃ α, degree D α = 1 := by
  classical
  obtain ⟨u, hu⟩ := positive_vertex D hz
  let δ (v w : D.V) : ℤ := if v = w then 1 else 0
  have hd (v : D.V) : degree D (δ v) = D.dimension v := by
    simp [degree, δ]
  let P (n : ℕ) : Prop := 0 < n ∧ ∃ α, degree D α = (n : ℤ)
  have hn : ∃ n, P n := ⟨_, hu, δ u, hd u⟩
  let k := Nat.find hn
  obtain ⟨hk, α, hα⟩ : P k := Nat.find_spec hn
  let e (v : D.V) := D.dimension v / k
  have hmul (v : D.V) : k * e v = D.dimension v := by
    have hm := Nat.mod_add_div (D.dimension v) k
    change D.dimension v % k + k * e v = D.dimension v at hm
    have h0 : D.dimension v % k = 0 := by
      by_contra! h
      apply (Nat.mod_lt (D.dimension v) hk).not_ge
      apply Nat.find_min' hn
      refine ⟨Nat.pos_of_ne_zero h, fun w => δ v w - (e v : ℤ) * α w, ?_⟩
      have he : degree D (fun w => δ v w - (e v : ℤ) * α w) =
          degree D (δ v) - (e v : ℤ) * degree D α := by
        unfold degree
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [he, hd, hα]
      have hcast := congrArg (fun n : ℕ => (n : ℤ)) hm
      rw [Nat.cast_add, Nat.cast_mul] at hcast
      nlinarith
    omega
  have hle : e ≤ D.dimension := fun v => Nat.div_le_self _ _
  have he0 : (∑ v, D.weight v * (e v : ℤ)) = 0 := by
    apply (mul_eq_zero.mp (show (k : ℤ) * (∑ v, D.weight v * (e v : ℤ)) = 0 from ?_)).resolve_left
      (by omega)
    rw [Finset.mul_sum]
    calc
      _ = ∑ v, D.weight v * (D.dimension v : ℤ) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [mul_left_comm, ← Nat.cast_mul, hmul]
      _ = 0 := hb
  rcases hi e hle he0 with he | he
  · have h := hmul u
    simp [he] at h
    omega
  · have h := hmul u
    rw [he] at h
    have h1 : k = 1 := Nat.eq_of_mul_eq_mul_right hu (h.trans (one_mul _).symm)
    exact ⟨α, hα.trans (by rw [h1, Nat.cast_one])⟩

theorem scalar_val (D : Datum) (c : ℂˣ) (v : D.V) :
    (scalarDiagonal D.dimension c v).val =
      (c : ℂ) • (1 : Matrix (Fin (D.dimension v)) (Fin (D.dimension v)) ℂ) := by
  apply Matrix.ext
  intro i j
  change Matrix.diagonal (fun _ => (c : ℂ)) i j = _
  by_cases h : i = j <;> simp [h]

theorem scalar_action (D : Datum) (M : RepSpace D) (c : ℂˣ) :
    basisAction D (scalarDiagonal D.dimension c) M = M := by
  apply (gauge_eq_iff D.source D.target D.dimension _ M M).mpr
  intro a
  rw [scalar_val D, scalar_val D, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

theorem stabilizer_scalar (D : Datum) (hz : Nonzero D) (M : Representatives D)
    (g : BasisChanges D) (hg : basisAction D g M.val = M.val) :
    ∃ c : ℂˣ, g = scalarDiagonal D.dimension c := by
  let f : VertexMap D.dimension ℂ := fun v => (g v).val
  have hf : commutation D.source D.target D.dimension M.val M.val f = 0 := by
    have he := gauge_commutes D.source D.target D.dimension g M.val
    unfold basisAction at hg
    rw [hg] at he
    exact he
  let φ := morphismOfCommutation D.source D.target D.dimension M.val M.val f hf
  obtain ⟨c, hc⟩ := KroneckerFiniteQuiverHom.stable_endomorphism_scalar M.property
    (positive_vertex D hz) φ
  have hval (v : D.V) : f v = c • (1 : Matrix (Fin (D.dimension v)) (Fin (D.dimension v)) ℂ) := by
    apply Matrix.toLin'.injective
    rw [map_smul]
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_one]
    exact hc v
  have hn : c ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := positive_vertex D hz
    apply gauge_vertexMap_nonzero D.dimension ⟨v, hv.ne'⟩ g
    change f = 0
    funext w
    rw [hval, h, zero_smul]
    rfl
  refine ⟨Units.mk0 c hn, ?_⟩
  funext v
  apply Units.ext
  rw [scalar_val D]
  exact hval v

def normalizeGauge (D : Datum) (α : D.V → ℤ) (g : BasisChanges D) : BasisChanges D :=
  scalarDiagonal D.dimension ((character D.dimension α ℂ g)⁻¹) * g

theorem normalized_action (D : Datum) (α : D.V → ℤ) (g : BasisChanges D) (M : RepSpace D) :
    basisAction D (normalizeGauge D α g) M = basisAction D g M := by
  unfold basisAction normalizeGauge
  rw [gauge_mul]
  exact scalar_action D _ _

theorem normalized_character (D : Datum) {α : D.V → ℤ} (hα : degree D α = 1)
    (g : BasisChanges D) : character D.dimension α ℂ (normalizeGauge D α g) = 1 := by
  unfold normalizeGauge
  unfold degree at hα
  rw [map_mul, character_scalarDiagonal, hα, zpow_one, inv_mul_cancel]

theorem normalized_unique (D : Datum) (hz : Nonzero D) {α : D.V → ℤ} (hα : degree D α = 1)
    (M : Representatives D) {g k : BasisChanges D}
    (he : basisAction D g M.val = basisAction D k M.val)
    (hg : character D.dimension α ℂ g = 1) (hk : character D.dimension α ℂ k = 1) :
    g = k := by
  have hs : basisAction D (k⁻¹ * g) M.val = M.val := by
    unfold basisAction at *
    rw [gauge_mul, he, ← gauge_mul, inv_mul_cancel, gauge_one]
  obtain ⟨c, hc⟩ := stabilizer_scalar D hz M _ hs
  have hu := congrArg (character D.dimension α ℂ) hc
  unfold degree at hα
  rw [map_mul, map_inv, hk, hg, character_scalarDiagonal, hα, zpow_one, inv_one, one_mul] at hu
  rw [← hu] at hc
  have hdiag : scalarDiagonal D.dimension (1 : ℂˣ) = (1 : BasisChanges D) := by
    funext v
    apply Units.ext
    rw [scalar_val D]
    simp
  have h1 : k⁻¹ * g = 1 := hc.trans hdiag
  exact (inv_mul_eq_one.mp h1).symm

abbrev Matched (D : Datum) :=
  {p : Representatives D × Representatives D //
    orbitRel D.source D.target D.dimension D.weight p.1 p.2}

theorem normalized_exists (D : Datum) (hz : Nonzero D) {α : D.V → ℤ} (hα : degree D α = 1)
    (p : Matched D) : ∃! g : BasisChanges D,
      basisAction D g p.val.1.val = p.val.2.val ∧ character D.dimension α ℂ g = 1 := by
  obtain ⟨g, hg⟩ := p.property
  have he : basisAction D (normalizeGauge D α g) p.val.1.val = p.val.2.val :=
    (normalized_action _ _ _ _).trans hg
  refine ⟨normalizeGauge D α g, ⟨he, normalized_character D hα g⟩, ?_⟩
  intro k hk
  exact normalized_unique D hz hα p.val.1 (hk.1.trans he.symm) hk.2 (normalized_character D hα g)

end KingWalterExperiment
