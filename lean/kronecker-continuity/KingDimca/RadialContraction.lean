import LiftCover
import Mathlib.Topology.TietzeExtension

/-!
# Radial contraction

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti MvPolynomial

variable {n : ℕ} {J : Type} [Fintype J]

def readPoint (e : J ≃ Fin n) (z : Fin (n + 1) → ℝ) : J → ℝ :=
  fun i => z (e i).castSucc

def radialGraph (e : J ≃ Fin n) (K : Set (J → ℝ)) (p : J → ℝ) :
    Set (Fin (n + 1) → ℝ) :=
  {z | readPoint e z ∈ K ∧ ‖z (Fin.last n) • (readPoint e z - p)‖ = 1}

/-- The reciprocal distance graph on a positive ray is cut out by a
polynomial vector of norm one. -/
theorem radialGraph_semi (e : J ≃ Fin n) {K : Set (J → ℝ)}
    (hs : IsSemialgebraic K) (p : J → ℝ) : IsSemialgebraic (radialGraph e K p) := by
  let P := fun i => (X (Fin.last n) * (X (e i).castSucc - C (p i)) :
    MvPolynomial (Fin (n + 1)) ℝ)
  have le := isSemialgebraic_setOf_dist_eval_le P (fun _ => C 0) (C 1)
  have lt := isSemialgebraic_setOf_dist_eval_lt P (fun _ => C 0) (C 1)
  convert (hs.preimage_comp (fun i => (e i).castSucc)).inter (le.inter lt.compl) using 1
  have he (z : Fin (n + 1) → ℝ) : (fun i => eval z (P i)) =
      z (Fin.last n) • (readPoint e z - p) := by
    funext i
    simp [P, readPoint]
  ext z
  simp only [radialGraph, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff, he,
    eval_C, ← Pi.zero_def, dist_zero_right, not_lt, ← le_antisymm_iff]
  rfl

theorem radialGraph_mem (e : J ≃ Fin n) {K : Set (J → ℝ)} {p : J → ℝ}
    {z : Fin (n + 1) → ℝ} (ht : 0 < z (Fin.last n)) :
    z ∈ radialGraph e K p ↔ readPoint e z ∈ K ∧ dist (readPoint e z) p = (z (Fin.last n))⁻¹ := by
  change readPoint e z ∈ K ∧ ‖z (Fin.last n) • (readPoint e z - p)‖ = 1 ↔ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, dist_eq_norm]
  exact and_congr_right fun _ => ⟨fun h => by
    apply mul_left_cancel₀ ht.ne'
    rw [h, mul_inv_cancel₀ ht.ne'], fun h => by rw [h, mul_inv_cancel₀ ht.ne']⟩

def puncturedCore (K : Set (J → ℝ)) (p : J → ℝ) (r : ℝ) : Set (J → ℝ) :=
  {x | x ∈ K ∧ 0 < dist x p ∧ dist x p ≤ r}

def radialChart (e : J ≃ Fin n) (K : Set (J → ℝ)) (p : J → ℝ) {b : ℝ} (hb : 0 < b) :
    puncturedCore K p b⁻¹ ≃ₜ {z : upperRegion n b // z.val ∈ radialGraph e K p} := by
  let A := puncturedCore K p b⁻¹
  let Z := {z : upperRegion n b | z.val ∈ radialGraph e K p}
  let f := fun x : A => (Fin.snoc (x.val ∘ e.symm) (dist x.val p)⁻¹ : Fin (n + 1) → ℝ)
  have last (x : A) : f x (Fin.last n) = (dist x.val p)⁻¹ := Fin.snoc_last _ _
  have read (x : A) : readPoint e (f x) = x.val := by
    funext i
    simp [readPoint, f]
  have hf (x : A) : f x ∈ upperRegion n b := by
    change b ≤ f x (Fin.last n)
    rw [last]
    simpa only [inv_inv] using inv_anti₀ x.property.2.1 x.property.2.2
  have hf' (x : A) : f x ∈ radialGraph e K p := by
    rw [radialGraph_mem e (hb.trans_le (hf x)), read, last, inv_inv]
    exact ⟨x.property.1, rfl⟩
  have cf : Continuous f := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [last]
      exact (continuous_subtypeVal.dist continuous_const).inv₀ fun x => x.property.2.1.ne'
    · simp only [f, Fin.snoc_castSucc, Function.comp_apply]
      exact (continuous_apply _).comp continuous_subtypeVal
  let g := fun z : Z => readPoint e z.val.val
  have cg : Continuous g := continuous_pi fun i =>
    (continuous_apply (e i).castSucc).comp (continuous_subtypeVal.comp continuous_subtypeVal)
  have hg (z : Z) : g z ∈ K ∧ dist (g z) p = (z.val.val (Fin.last n))⁻¹ :=
    (radialGraph_mem e (hb.trans_le z.val.property)).mp z.property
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
      · rw [last, show dist (⟨g z, mem z⟩ : A).val p = _ from (hg z).2, inv_inv]
      · simp [f, g, readPoint]
    continuous_toFun := (cf.subtype_mk hf).subtype_mk hf'
    continuous_invFun := cg.subtype_mk mem }

/-- One radial product on a whole punctured neighborhood of any point. -/
theorem punctured_product {K : Set (J → ℝ)} (hs : IsSemialgebraic K) (p : J → ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∃ F : Type, ∃ _ : TopologicalSpace F,
      ∃ u : puncturedCore K p b⁻¹ ≃ₜ F × Ici b,
        ∀ x, (u x).2.val = (dist x.val p)⁻¹ := by
  let e := Fintype.equivFin J
  obtain ⟨b, hb, F, tF, u, hu⟩ := semialgebraic_ray (radialGraph_semi e hs p) 1
  have pos := zero_lt_one.trans_le hb
  let j := radialChart e K p pos
  refine ⟨b, pos, F, tF, j.trans u, fun x => (hu (j x)).trans ?_⟩
  change (Fin.snoc (x.val ∘ e.symm) (dist x.val p)⁻¹ : Fin (Fintype.card J + 1) → ℝ)
    (Fin.last _) = _
  rw [Fin.snoc_last]

/-- On the punctured product, decreasing the radius by a factor t
defines a contraction that extends over the missing center and t = 0. -/
theorem radial_contraction {K : Set (J → ℝ)} (hs : IsSemialgebraic K)
    {p : J → ℝ} (hp : p ∈ K) :
    ∃ r : ℝ, 0 < r ∧ ∃ h : C(↥(K ∩ Metric.closedBall p r) × unitInterval, J → ℝ),
      (∀ x, h (x, 0) = p) ∧ (∀ x, h (x, 1) = x.val) ∧
      ∀ z, h z ∈ K ∧ dist (h z) p = z.2.val * dist z.1.val p := by
  classical
  obtain ⟨b, hb, F, tF, e, he⟩ := punctured_product hs p
  let D := K ∩ Metric.closedBall p b⁻¹
  let d := fun z : ↥D × unitInterval => z.2.val * dist z.1.val p
  have cd : Continuous d := by unfold d; fun_prop
  have le (z : ↥D × unitInterval) : d z ≤ dist z.1.val p := mul_le_of_le_one_left dist_nonneg z.2.property.2
  let U := {z : ↥D × unitInterval | 0 < d z}
  have op : IsOpen U := isOpen_lt continuous_const cd
  let y := fun z : U => (⟨z.val.1.val, z.val.1.property.1, lt_of_lt_of_le z.property (le z.val),
    Metric.mem_closedBall.mp z.val.1.property.2⟩ : puncturedCore K p b⁻¹)
  have cy : Continuous y := by unfold y; fun_prop
  have bd (z : U) : b ≤ (d z.val)⁻¹ := by
    have hz : d z.val ≤ b⁻¹ := (le z.val).trans (Metric.mem_closedBall.mp z.val.1.property.2)
    simpa only [inv_inv] using inv_anti₀ (show 0 < d z.val from z.property) hz
  let t := fun z : U => (⟨(d z.val)⁻¹, bd z⟩ : Ici b)
  have ct : Continuous t := ((cd.comp continuous_subtypeVal).inv₀
    (fun z => (show 0 < d z.val from z.property).ne')).subtype_mk _
  let g := fun z : U => e.symm ((e (y z)).1, t z)
  have cg : Continuous g := e.symm.continuous.comp (((e.continuous.comp cy).fst).prodMk ct)
  let f := fun z : ↥D × unitInterval => if h : z ∈ U then (g ⟨z, h⟩).val else p
  have eq (z : ↥D × unitInterval) : f z ∈ K ∧ dist (f z) p = d z := by
    unfold f
    split
    next h =>
      let a : U := ⟨z, h⟩
      refine ⟨(g a).property.1, ?_⟩
      have hh := he (g a)
      unfold g at hh
      rw [e.apply_symm_apply] at hh
      exact inv_injective (show (d z)⁻¹ = (dist (g a).val p)⁻¹ from hh).symm
    next h =>
      have hn : 0 ≤ d z := mul_nonneg z.2.property.1 dist_nonneg
      exact ⟨hp, (dist_self p).trans (le_antisymm hn (le_of_not_gt h))⟩
  have cf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z ∈ U
    · have cu : ContinuousOn f U := by
        rw [continuousOn_iff_continuous_domRestrict]
        have h : U.domRestrict f = fun x : U => (g x).val := by
          funext x
          exact dite_eq_left x.property
        rw [h]
        exact continuous_subtypeVal.comp cg
      exact cu.continuousAt (op.mem_nhds hz)
    · have hf : f z = p := by simp [f, hz]
      have h0 : d z = 0 := by rw [← (eq z).2, hf, dist_self]
      rw [Metric.continuousAt_iff]
      intro ε hε
      simp only [hf, fun y => (eq y).2]
      exact Metric.eventually_nhds_iff.mp (cd.continuousAt.eventually (gt_mem_nhds (h0.trans_lt hε)))
  refine ⟨b⁻¹, inv_pos.mpr hb, ⟨f, cf⟩, ?_, ?_, eq⟩
  · intro x
    exact dist_eq_zero.mp (by simpa [d] using (eq (x, 0)).2)
  · intro x
    change f (x, 1) = x.val
    by_cases hx : (x, (1 : unitInterval)) ∈ U
    · let a : U := ⟨(x, 1), hx⟩
      have ht : t a = (e (y a)).2 := by
        apply Subtype.ext
        rw [he]
        simp [t, d, a, y]
      unfold f
      rw [dite_eq_left hx]
      change (e.symm ((e (y a)).1, t a)).val = x.val
      rw [ht]
      exact congrArg Subtype.val (e.symm_apply_apply (y a))
    · have hz : f (x, 1) = p := by simp [f, hx]
      have h := (eq (x, 1)).2
      rw [hz, dist_self] at h
      exact hz.trans (dist_eq_zero.mp (by simpa [d] using h.symm : dist x.val p = 0)).symm

/-- Extend the local contraction to an ambient homotopy. Subtracting
the linear interpolation of the two endpoint errors makes both endpoints
exact everywhere while leaving the controlled part unchanged. -/
theorem ambient_contraction {K : Set (J → ℝ)} (hc : IsClosed K)
    (hs : IsSemialgebraic K) {p : J → ℝ} (hp : p ∈ K) :
    ∃ r : ℝ, 0 < r ∧ ∃ h : C((J → ℝ) × unitInterval, J → ℝ),
      (∀ x, h (x, 0) = p) ∧ (∀ x, h (x, 1) = x) ∧
      ∀ x ∈ K, dist x p ≤ r → ∀ t : unitInterval,
        h (x, t) ∈ K ∧ dist (h (x, t)) p = t.val * dist x p := by
  obtain ⟨r, hr, f, f0, f1, fd⟩ := radial_contraction hs hp
  let A := K ∩ Metric.closedBall p r
  let B := (Prod.fst : (J → ℝ) × unitInterval → J → ℝ) ⁻¹' A
  have hb : IsClosed B := (hc.inter Metric.isClosed_closedBall).preimage continuous_fst
  let j := fun z : B => ((⟨z.val.1, z.property⟩ : A), z.val.2)
  have cj : Continuous j := ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtypeVal)
  obtain ⟨g, hg⟩ := (f.comp ⟨j, cj⟩).exists_restrict_eq hb
  have agree (x : A) (t : unitInterval) : g (x.val, t) = f (x, t) :=
    DFunLike.congr_fun hg (⟨(x.val, t), x.property⟩ : B)
  let h := fun z : (J → ℝ) × unitInterval =>
    g z + (1 - z.2.val) • (p - g (z.1, 0)) + z.2.val • (z.1 - g (z.1, 1))
  have ch : Continuous h := by unfold h; fun_prop
  refine ⟨r, hr, ⟨h, ch⟩, ?_, ?_, ?_⟩
  · intro x
    change h (x, 0) = p
    simp [h]
  · intro x
    change h (x, 1) = x
    simp [h]
  · intro x hx he t
    let y : A := ⟨x, hx, Metric.mem_closedBall.mpr he⟩
    have eq : h (y.val, t) = f (y, t) := by
      simp only [h, agree, f0, f1, sub_self, smul_zero, add_zero]
    change h (y.val, t) ∈ K ∧ dist (h (y.val, t)) p = _
    rw [eq]
    exact fd (y, t)

/-- A uniform scale for moving any sufficiently small patch into K.
The center of the contraction may depend on the patch. -/
theorem uniform_patch_contraction {K : Set (J → ℝ)} (hk : IsCompact K)
    (hs : IsSemialgebraic K) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∃ h : C((J → ℝ) × unitInterval, J → ℝ),
      (∀ y, h (y, 0) ∈ K) ∧ (∀ y, h (y, 1) = y) ∧
      ∀ y ∈ K, dist y x < δ → ∀ t : unitInterval,
        h (y, t) ∈ K ∧ dist (h (y, t)) x < ε := by
  classical
  choose r hr f f0 f1 hf using fun p : K => ambient_contraction hk.isClosed hs p.property
  let a := fun p : K => min (r p / 3) (ε / 4)
  have ha (p : K) : 0 < a p := lt_min (by linarith [hr p]) (by linarith)
  obtain ⟨s, cover⟩ := hk.elim_finite_subcover (fun p : K => Metric.ball p.val (a p))
    (fun _ => Metric.isOpen_ball) (fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (ha _)⟩)
  have small : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ s, δ ≤ a p := by
    by_cases h : s.Nonempty
    · obtain ⟨p, _, hmin⟩ := Finset.exists_min_image s a h
      exact ⟨a p, ha p, hmin⟩
    · exact ⟨1, zero_lt_one, fun p hp => (h ⟨p, hp⟩).elim⟩
  obtain ⟨δ, hd, hδ⟩ := small
  refine ⟨δ, hd, fun x hx => ?_⟩
  obtain ⟨p, hp, hx'⟩ := mem_iUnion₂.mp (cover hx)
  have xp : dist x p.val < a p := Metric.mem_ball.mp hx'
  have ar : a p ≤ r p / 3 := min_le_left _ _
  have ae : a p ≤ ε / 4 := min_le_right _ _
  refine ⟨f p, fun y => (f0 p y).symm ▸ p.property, f1 p, fun y hy hxy t => ?_⟩
  have yp : dist y p.val < 2 * a p := by linarith [dist_triangle y x p.val, hδ p hp]
  obtain ⟨mem, eq⟩ := hf p y hy (by linarith [hr p]) t
  refine ⟨mem, ?_⟩
  have hle : dist (f p (y, t)) p.val ≤ dist y p.val :=
    eq.le.trans (mul_le_of_le_one_left dist_nonneg t.property.2)
  linarith [dist_triangle (f p (y, t)) p.val x, dist_comm x p.val]

end KingDimcaExperiment

#print axioms KingDimcaExperiment.readPoint
#print axioms KingDimcaExperiment.radialGraph
#print axioms KingDimcaExperiment.radialGraph_semi
#print axioms KingDimcaExperiment.radialGraph_mem
#print axioms KingDimcaExperiment.puncturedCore
#print axioms KingDimcaExperiment.radialChart
#print axioms KingDimcaExperiment.punctured_product
#print axioms KingDimcaExperiment.radial_contraction
#print axioms KingDimcaExperiment.ambient_contraction
#print axioms KingDimcaExperiment.uniform_patch_contraction
