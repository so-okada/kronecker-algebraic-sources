import KroneckerReinekeStableLocus
import KroneckerReinekeProjectiveGauge

/-! A nontrivial subrepresentation of weight zero degenerates the tuple
to its associated graded, with a non-scalar stabilizer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Reineke.King
open Reineke.Coordinates KroneckerPublishedModuli KroneckerRingQuiverFamilies
open KroneckerFiniteQuiverHom KroneckerKingCharacter KingWalterExperiment KingDimcaExperiment
open scoped Matrix.Norms.Elementwise Topology
open Filter
variable {D : Datum} {M : Ambient D} {e : D.V → ℕ}
    (W : SubrepresentationMatrices D.source D.target D.dimension M e)

theorem scalar_contraction (he : 0 < ∑ v, e v)
    (c : ℂˣ) (hc : contractGauge D W 2 (by norm_num) = scalarDiagonal D.dimension c) :
    e = D.dimension := by
  have h (v : D.V) : 1 + W.inclusion v * W.retraction v =
      c.val • (1 : Matrix (Fin (D.dimension v)) (Fin (D.dimension v)) ℂ) := by
    have hv := congrArg Units.val (congrFun hc v)
    rw [scalar_val D] at hv
    change 1 + (((2:ℝ) : ℂ) - 1) • (W.inclusion v * W.retraction v) = _ at hv
    norm_num at hv
    exact hv
  obtain ⟨v,hv⟩ : ∃ v, 0 < e v := by
    by_contra! hn
    have hz : ∀ v, e v = 0 := fun v => Nat.eq_zero_of_le_zero (hn v)
    simp [hz] at he
  have eq := congrArg (fun A => W.retraction v * A * W.inclusion v) (h v)
  rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, W.left_inverse, Matrix.one_mul,
    Matrix.add_mul, W.left_inverse, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    W.left_inverse] at eq
  let i : Fin (e v) := ⟨0,hv⟩
  have hz : (2 : ℂ) = c.val := by
    simpa [one_add_one_eq_two] using congrArg (fun A => A i i) eq
  funext u
  have ht := congrArg Matrix.trace (h u)
  rw [Matrix.trace_add,Matrix.trace_mul_comm,W.left_inverse,Matrix.trace_smul,
    Matrix.trace_one,Matrix.trace_one,Fintype.card_fin,Fintype.card_fin,← hz,
    smul_eq_mul,two_mul] at ht
  exact_mod_cast add_left_cancel ht

def splitPoint : Ambient D := M - offBlock D W

theorem fixes_split :
    basisAction D (contractGauge D W 2 (by norm_num)) (splitPoint W) = splitPoint W := by
  apply (gauge_eq_iff D.source D.target D.dimension _ _ _).mpr
  intro a
  have h : projector D W (D.target a) * offBlock D W a = offBlock D W a := by
    unfold offBlock
    rw [Matrix.mul_sub,← Matrix.mul_assoc,projector_idem,projector_invariant]
  change (1 + (((2:ℝ) : ℂ) - 1) • projector D W (D.target a)) * (M a - offBlock D W a) =
    (M a - offBlock D W a) * (1 + (((2:ℝ) : ℂ) - 1) • projector D W (D.source a))
  rw [show ((2:ℝ) : ℂ) - 1 = 1 by norm_num,one_smul,one_smul,
    Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.mul_sub,h,Matrix.sub_mul,offBlock_zero,sub_zero]
  unfold offBlock
  abel

theorem split_mem (Z : Set (Ambient D)) (hz : IsClosed Z)
    (h : ∀ c : ℝ, ∀ hc : 0 < c, basisAction D (contractGauge D W c hc) M ∈ Z) :
    splitPoint W ∈ Z := by
  let F (c : ℝ) := M + ((c : ℂ) - 1) • offBlock D W
  have hc : Continuous F := by
    apply continuous_pi
    intro a
    apply continuous_matrix
    intro i j
    change Continuous (fun c : ℝ => M a i j + ((c : ℂ) - 1) * offBlock D W a i j)
    fun_prop
  have hm : F 0 ∈ Z := by
    apply hz.mem_of_tendsto (hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0))
    filter_upwards [self_mem_nhdsWithin] with c hpos
    rw [show F c = _ from (contraction_formula D W c hpos).symm]
    exact h c hpos
  simpa [F,splitPoint,sub_eq_add_neg] using hm

end Reineke.King

namespace Reineke.King
open Reineke.Coordinates KroneckerPublishedModuli KroneckerRingQuiverFamilies
open KroneckerFiniteQuiverHom KroneckerKingCharacter KingWalterExperiment KingDimcaExperiment
open scoped Matrix.Norms.Elementwise
variable {D : Datum} {M : Ambient D} {e : D.V → ℕ}
    (W : SubrepresentationMatrices D.source D.target D.dimension M e)

/-- Every individual semi-invariant nonzero at M stays nonzero at the
split limit for a subrepresentation of weight zero. -/
theorem split_nonzero (hw : (∑ v, D.weight v * (e v : ℤ)) = 0)
    {n : ℕ} (f : Form D n) (hf : value (D := D) f.poly M ≠ 0) :
    value (D := D) f.poly (splitPoint W) ≠ 0 := by
  let F := value (D := D) f.poly
  have hc : Continuous F := by
    have he : Continuous (entries (D := D)) := by
      apply continuous_pi
      intro k
      exact (continuous_apply k.1).matrix_elem k.2.1 k.2.2
    exact (MvPolynomial.continuous_eval f.poly).comp he
  have heq : ‖F (splitPoint W)‖ = ‖F M‖ := by
    apply split_mem W {A | ‖F A‖ = ‖F M‖} (isClosed_eq hc.norm continuous_const)
    intro c h
    let g := contractGauge D W c h
    have hlog := log_factor (D := D) g n
    rw [show logWeight D g = 0 by rw [logWeight_contract,hw]; simp,mul_zero] at hlog
    have hu := congrArg Real.exp hlog
    rw [Real.exp_log (norm_pos_iff.mpr (factor (D := D) g n).ne_zero),Real.exp_zero] at hu
    change ‖value (D := D) f.poly (gauge D.source D.target D.dimension g M)‖ = _
    rw [f.law,norm_mul,hu,one_mul]
  exact norm_ne_zero_iff.mp (heq.symm ▸ norm_ne_zero_iff.mpr hf)

theorem split_visible (hw : (∑ v, D.weight v * (e v : ℤ)) = 0)
    (hs : CharacterSemistable (D := D) M) :
    CharacterSemistable (D := D) (splitPoint W) := by
  obtain ⟨n,hn,f,hf⟩ := hs
  exact ⟨n,hn,f,split_nonzero W hw f hf⟩

theorem effective_numerical (hb : Balanced D) (hs : EffectiveStable (D := D) M) :
    stableAt D M := by
  refine ⟨hb,?_⟩
  intro U hu hp
  obtain ⟨W⟩ := subrep_hasMatrixWitness D.source D.target D.dimension M U
  obtain ⟨n,hn,f,hf⟩ := hs.1
  refine lt_of_le_of_ne (nonpositive f hn M hf W) ?_
  intro hw
  obtain ⟨S,hS⟩ := hs.2.1
  have hv := split_visible W hw hs.1
  obtain ⟨g,hg⟩ := (hS (splitPoint W) hv).mpr (by
    intro p h
    apply split_mem W {A | value (D := D) p A = 0}
    · exact isClosed_eq ((MvPolynomial.continuous_eval p).comp
        (continuous_pi fun k => (continuous_apply k.1).matrix_elem k.2.1 k.2.2)) continuous_const
    · intro c hc
      let t := contractGauge D W c hc
      let A := basisAction D t M
      have hA : CharacterSemistable (D := D) A := by
        refine ⟨n,hn,f,?_⟩
        change value (D := D) f.poly (gauge D.source D.target D.dimension t M) ≠ 0
        rw [f.law]
        exact mul_ne_zero (factor (D := D) t n).ne_zero hf
      exact (hS A hA).mp ⟨t,rfl⟩ p h)
  let t := contractGauge D W 2 (by norm_num)
  have hfix : basisAction D (g⁻¹ * (t * g)) M = M := by
    have hh : basisAction D t (splitPoint W) = splitPoint W := fixes_split W
    unfold basisAction at *
    rw [gauge_mul,gauge_mul,hg,hh,← hg,← gauge_mul,inv_mul_cancel,gauge_one]
  obtain ⟨c,hc⟩ := hs.2.2 _ hfix
  have hcentr : g * scalarDiagonal D.dimension c = scalarDiagonal D.dimension c * g := by
    funext v
    apply Units.ext
    rw [Pi.mul_apply,Pi.mul_apply,Units.val_mul,Units.val_mul,scalar_val D,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  have he : t = scalarDiagonal D.dimension c := by
    suffices h : t * g = scalarDiagonal D.dimension c * g from mul_right_cancel h
    rw [← hcentr,← hc,mul_inv_cancel_left]
  have hfull := scalar_contraction W hu c he
  change (∑ v, Module.finrank ℂ (U.space v)) < _ at hp
  rw [hfull] at hp
  exact lt_irrefl _ hp

end Reineke.King
