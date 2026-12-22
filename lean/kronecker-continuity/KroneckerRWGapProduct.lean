import KingDimcaProof

/-! Adapt the reciprocal graph in KingDimca/RadialContraction to the
displacement of a coordinate permutation. The product is needed only
off the fixed set. It need not extend over the zero fiber. -/
noncomputable section
set_option autoImplicit false
namespace TorusLocalization
open Set TauCeti MvPolynomial KingDimcaExperiment

variable {n : ℕ} {J : Type} [Fintype J]

def gapGraph (e : J ≃ Fin n) (K : Set (J → ℝ)) (p : J → J) :
    Set (Fin (n + 1) → ℝ) :=
  {z | readPoint e z ∈ K ∧ ‖z (Fin.last n) • (readPoint e z - readPoint e z ∘ p)‖ = 1}

/-- The reciprocal distance graph on a positive ray is cut out by a
polynomial vector of norm one. -/
theorem gapGraph_semi (e : J ≃ Fin n) {K : Set (J → ℝ)}
    (hs : IsSemialgebraic K) (p : J → J) : IsSemialgebraic (gapGraph e K p) := by
  let P := fun i => (X (Fin.last n) * (X (e i).castSucc - X (e (p i)).castSucc) :
    MvPolynomial (Fin (n + 1)) ℝ)
  have le := isSemialgebraic_setOf_dist_eval_le P (fun _ => C 0) (C 1)
  have lt := isSemialgebraic_setOf_dist_eval_lt P (fun _ => C 0) (C 1)
  convert (hs.preimage_comp (fun i => (e i).castSucc)).inter (le.inter lt.compl) using 1
  have he (z : Fin (n + 1) → ℝ) : (fun i => eval z (P i)) =
      z (Fin.last n) • (readPoint e z - readPoint e z ∘ p) := by
    funext i
    simp [P, readPoint]
  ext z
  simp only [gapGraph, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff, he,
    eval_C, ← Pi.zero_def, dist_zero_right, not_lt, ← le_antisymm_iff]
  rfl

theorem gapGraph_mem (e : J ≃ Fin n) {K : Set (J → ℝ)} {p : J → J}
    {z : Fin (n + 1) → ℝ} (ht : 0 < z (Fin.last n)) :
    z ∈ gapGraph e K p ↔ readPoint e z ∈ K ∧ dist (readPoint e z) (readPoint e z ∘ p) = (z (Fin.last n))⁻¹ := by
  change readPoint e z ∈ K ∧ ‖z (Fin.last n) • (readPoint e z - readPoint e z ∘ p)‖ = 1 ↔ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, dist_eq_norm]
  exact and_congr_right fun _ => ⟨fun h => by
    apply mul_left_cancel₀ ht.ne'
    rw [h, mul_inv_cancel₀ ht.ne'], fun h => by rw [h, mul_inv_cancel₀ ht.ne']⟩

def annulus (K : Set (J → ℝ)) (p : J → J) (r : ℝ) : Set (J → ℝ) :=
  {x | x ∈ K ∧ 0 < dist x (x ∘ p) ∧ dist x (x ∘ p) ≤ r}

def gapChart (e : J ≃ Fin n) (K : Set (J → ℝ)) (p : J → J) {b : ℝ} (hb : 0 < b) :
    annulus K p b⁻¹ ≃ₜ {z : upperRegion n b // z.val ∈ gapGraph e K p} := by
  let A := annulus K p b⁻¹
  let Z := {z : upperRegion n b | z.val ∈ gapGraph e K p}
  let f := fun x : A => (Fin.snoc (x.val ∘ e.symm) (dist x.val (x.val ∘ p))⁻¹ : Fin (n + 1) → ℝ)
  have last (x : A) : f x (Fin.last n) = (dist x.val (x.val ∘ p))⁻¹ := Fin.snoc_last _ _
  have read (x : A) : readPoint e (f x) = x.val := by
    funext i
    simp [readPoint, f]
  have hf (x : A) : f x ∈ upperRegion n b := by
    change b ≤ f x (Fin.last n)
    rw [last]
    simpa only [inv_inv] using inv_anti₀ x.property.2.1 x.property.2.2
  have hf' (x : A) : f x ∈ gapGraph e K p := by
    rw [gapGraph_mem e (hb.trans_le (hf x)), read, last, inv_inv]
    exact ⟨x.property.1, rfl⟩
  have cf : Continuous f := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [last]
      exact (continuous_subtypeVal.dist (continuous_pi fun i =>
        (continuous_apply (p i)).comp continuous_subtypeVal)).inv₀ fun x => x.property.2.1.ne'
    · simp only [f, Fin.snoc_castSucc, Function.comp_apply]
      exact (continuous_apply _).comp continuous_subtypeVal
  let g := fun z : Z => readPoint e z.val.val
  have cg : Continuous g := continuous_pi fun i =>
    (continuous_apply (e i).castSucc).comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have hg (z : Z) : g z ∈ K ∧ dist (g z) (g z ∘ p) = (z.val.val (Fin.last n))⁻¹ :=
    (gapGraph_mem e (hb.trans_le z.val.property)).mp z.property
  have mem (z : Z) : g z ∈ A := by
    refine ⟨(hg z).1, ?_⟩
    rw [(hg z).2]
    exact ⟨inv_pos.mpr (hb.trans_le z.val.property), inv_anti₀ hb z.val.property⟩
  exact {
    toFun := fun x => ⟨⟨f x, hf x⟩, hf' x⟩
    invFun := fun z => ⟨g z, mem z⟩
    left_inv := fun x => Subtype.ext (read x)
    right_inv := by
      intro z
      apply Subtype.ext
      apply Subtype.ext
      change f ⟨g z, mem z⟩ = z.val.val
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [last, show dist (⟨g z, mem z⟩ : A).val ((⟨g z, mem z⟩ : A).val ∘ p) = _ from (hg z).2, inv_inv]
      · simp [f, g, readPoint]
    continuous_toFun := (cf.subtype_mk hf).subtype_mk hf'
    continuous_invFun := cg.subtype_mk mem }

/-- A product over the positive displacements sufficiently close to zero. -/
theorem gap_product {K : Set (J → ℝ)} (hs : IsSemialgebraic K) (p : J → J) :
    ∃ b : ℝ, 0 < b ∧ ∃ F : Type, ∃ _ : TopologicalSpace F,
      ∃ u : annulus K p b⁻¹ ≃ₜ F × Ici b,
        ∀ x, (u x).2.val = (dist x.val (x.val ∘ p))⁻¹ := by
  let e := Fintype.equivFin J
  obtain ⟨b, hb, F, tF, u, hu⟩ := semialgebraic_ray (gapGraph_semi e hs p) 1
  have pos := zero_lt_one.trans_le hb
  let j := gapChart e K p pos
  refine ⟨b, pos, F, tF, j.trans u, fun x => (hu (j x)).trans ?_⟩
  change (Fin.snoc (x.val ∘ e.symm) (dist x.val (x.val ∘ p))⁻¹ : Fin (Fintype.card J + 1) → ℝ)
    (Fin.last _) = _
  rw [Fin.snoc_last]

end TorusLocalization
