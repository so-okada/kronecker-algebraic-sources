import RadialContraction
import Mathlib.Topology.UrysohnsLemma

/-!
# Patches indexed by colors

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set Metric Filter Topology

variable {J : Type} [Fintype J]

/-- Color lattice cubes by residues modulo four. The number of colors
does not depend on the mesh or on the compact set. -/
def latticeColor (z : J → ℤ) : J → Fin 4 :=
  fun i => ⟨(z i % 4).toNat, by omega⟩

def latticePoint (s : ℝ) (z : J → ℤ) : J → ℝ := fun i => (z i : ℝ) * s

theorem lattice_near {s : ℝ} (hs : 0 < s) (x : J → ℝ) :
    ∃ z : J → ℤ, dist x (latticePoint s z) < s := by
  let z := fun i => ⌊x i / s⌋
  refine ⟨z, (dist_pi_lt_iff hs).mpr fun i => ?_⟩
  have a : (z i : ℝ) * s ≤ x i := (le_div_iff₀ hs).mp (Int.floor_le _)
  have b : x i < ((z i : ℝ) + 1) * s := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)
  rw [Real.dist_eq, abs_lt]
  unfold latticePoint
  constructor <;> linarith

theorem lattice_unique {s : ℝ} (hs : 0 < s) {x : J → ℝ} {u v : J → ℤ}
    (hc : latticeColor u = latticeColor v)
    (hu : dist x (latticePoint s u) < 2 * s) (hv : dist x (latticePoint s v) < 2 * s) :
    u = v := by
  have h : dist (latticePoint s u) (latticePoint s v) < 4 * s := by
    linarith [dist_triangle (latticePoint s u) x (latticePoint s v),
      dist_comm x (latticePoint s u), dist_comm x (latticePoint s v)]
  funext i
  have hi := (dist_pi_lt_iff (by linarith : 0 < 4 * s)).mp h i
  rw [Real.dist_eq, abs_lt] at hi
  unfold latticePoint at hi
  have a : (u i : ℝ) - v i < 4 :=
    lt_of_mul_lt_mul_right (by rw [sub_mul]; exact hi.2) hs.le
  have b : (-4 : ℝ) < (u i : ℝ) - v i :=
    lt_of_mul_lt_mul_right (by rw [sub_mul, neg_mul]; exact hi.1) hs.le
  have ha : u i - v i < 4 := by exact_mod_cast a
  have hb : -4 < u i - v i := by exact_mod_cast b
  have eq : (u i % 4).toNat = (v i % 4).toNat := congrArg Fin.val (congrFun hc i)
  omega

/-- Each color has disjoint active patches. Every point of K has a
whole ambient neighborhood on which one of the cutoff functions is zero. -/
theorem colored_patches {K : Set (J → ℝ)} (hk : IsCompact K) {δ : ℝ} (hd : 0 < δ) :
    ∃ ι : Type, ∃ _ : Fintype ι, ∃ c : ι → J → Fin 4, ∃ p : ι → K,
    ∃ τ : ι → C(J → ℝ, unitInterval),
      (∀ x ∈ K, ∃ i, ∀ᶠ z in 𝓝 x, τ i z = 0) ∧
      (∀ i x, τ i x ≠ 1 → dist x (p i).val < δ) ∧
      ∀ i j x, c i = c j → τ i x ≠ 1 → τ j x ≠ 1 → i = j := by
  classical
  let s := δ / 4
  have hs : 0 < s := by unfold s; linarith
  let L := {z : J → ℤ | ∃ x : K, dist x.val (latticePoint s z) < s}
  let a := fun z : L => latticePoint s z.val
  have cover : K ⊆ ⋃ z : L, ball (a z) s := by
    intro x hx
    obtain ⟨z, hz⟩ := lattice_near hs x
    exact mem_iUnion.mpr ⟨⟨z, ⟨⟨x, hx⟩, hz⟩⟩, hz⟩
  obtain ⟨I, hI⟩ := hk.elim_finite_subcover (fun z : L => ball (a z) s) (fun _ => isOpen_ball) cover
  choose p hp using fun i : I => (show ∃ x : K, dist x.val (a i.val) < s from i.val.property)
  have cut (i : I) : ∃ f : C(J → ℝ, unitInterval),
      (∀ x, dist x (a i.val) ≤ s → f x = 0) ∧
      ∀ x, f x ≠ 1 → dist x (a i.val) < 2 * s := by
    have dis : Disjoint (closedBall (a i.val) s) (ball (a i.val) (2 * s))ᶜ := by
      refine disjoint_left.mpr fun x hx h => h ?_
      exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))
    obtain ⟨f, hz, ho, hf⟩ := exists_continuous_zero_one_of_isClosed
      isClosed_closedBall isOpen_ball.isClosed_compl dis
    refine ⟨⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩,
      fun x h => Subtype.ext (hz (mem_closedBall.mpr h)), fun x h => ?_⟩
    by_contra! hn
    exact h (Subtype.ext (ho (show x ∈ (ball (a i.val) (2 * s))ᶜ from not_lt.mpr hn)))
  choose τ hz ho using cut
  refine ⟨I, inferInstance, fun i => latticeColor i.val.val, p, τ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI hx)
    refine ⟨⟨i, hi⟩, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hxi] with z hz'
    exact hz _ z (mem_ball.mp hz').le
  · intro i x h
    have h' := ho i x h
    have h'' := hp i
    linarith [dist_triangle x (a i.val) (p i).val, dist_comm (a i.val) (p i).val,
      show δ = 4 * s by unfold s; ring]
  · intro i j x hc hi hj
    exact Subtype.ext (Subtype.ext (lattice_unique hs hc (ho i x hi) (ho j x hj)))

variable {K : Set (J → ℝ)}

/-- A whole color moves in one homotopy. Only one summand can be
nonzero at a given point, even though every summand is continuous. -/
theorem patch_step {ι : Type} [Fintype ι] (c : ι → J → Fin 4) (a : J → Fin 4)
    (p : ι → K) (τ : ι → C(J → ℝ, unitInterval)) {δ ε : ℝ}
    (localize : ∀ i x, τ i x ≠ 1 → dist x (p i).val < δ)
    (dis : ∀ i j x, c i = c j → τ i x ≠ 1 → τ j x ≠ 1 → i = j)
    (h : ι → C((J → ℝ) × unitInterval, J → ℝ))
    (h0 : ∀ i y, h i (y, 0) ∈ K) (h1 : ∀ i y, h i (y, 1) = y)
    (control : ∀ i y, y ∈ K → dist y (p i).val < 2 * δ → ∀ t : unitInterval,
      h i (y, t) ∈ K ∧ dist (h i (y, t)) (p i).val < ε / 2) (small : δ ≤ ε / 2) :
    ∃ H : C((J → ℝ) × (J → ℝ) × unitInterval, J → ℝ),
      (∀ x y, H (x, y, 1) = y) ∧
      (∀ x y, y ∈ K → dist y x < δ → ∀ t,
        H (x, y, t) ∈ K ∧ dist (H (x, y, t)) x < ε) ∧
      ∀ i, c i = a → ∀ x, τ i x = 0 → ∀ y, H (x, y, 0) ∈ K := by
  classical
  let s := Finset.univ.filter fun i => c i = a
  let d := fun i (z : (J → ℝ) × (J → ℝ) × unitInterval) =>
    h i (z.2.1, max (τ i z.1) z.2.2) - z.2.1
  have cd (i) : Continuous (d i) := by unfold d; fun_prop
  let H := fun z : (J → ℝ) × (J → ℝ) × unitInterval => z.2.1 + ∑ i ∈ s, d i z
  have ch : Continuous H := by unfold H; fun_prop
  have off (i x y t) (hi : τ i x = 1) : d i (x, y, t) = 0 := by
    have top : t ≤ (1 : unitInterval) := t.property.2
    simp [d, hi, max_eq_left top, h1]
  have active (i) (hi : c i = a) (x) (hx : τ i x ≠ 1) (y t) :
      H (x, y, t) = h i (y, max (τ i x) t) := by
    unfold H
    rw [Finset.sum_eq_single_of_mem i (show i ∈ s from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)]
    · simp [d]
    · intro j hj ne
      exact off j x y t (by
        by_contra hn
        exact ne (dis j i x ((Finset.mem_filter.mp hj).2.trans hi.symm) hn hx))
  refine ⟨⟨H, ch⟩, ?_, ?_, ?_⟩
  · intro x y
    have z (i) : d i (x, y, 1) = 0 := by
      have top : τ i x ≤ (1 : unitInterval) := (τ i x).property.2
      simp [d, max_eq_right top, h1]
    change H (x, y, 1) = _
    unfold H
    rw [Finset.sum_eq_zero (fun i _ => z i), add_zero]
  · intro x y hy hxy t
    change H (x, y, t) ∈ K ∧ dist (H (x, y, t)) x < ε
    by_cases ex : ∃ i ∈ s, τ i x ≠ 1
    · obtain ⟨i, hi, hx⟩ := ex
      rw [active i (Finset.mem_filter.mp hi).2 x hx]
      have near := localize i x hx
      have close : dist y (p i).val < 2 * δ := by linarith [dist_triangle y x (p i).val]
      obtain ⟨mem, bd⟩ := control i y hy close (max (τ i x) t)
      refine ⟨mem, ?_⟩
      linarith [dist_triangle (h i (y, max (τ i x) t)) (p i).val x, dist_comm x (p i).val]
    · push Not at ex
      unfold H
      rw [Finset.sum_eq_zero (fun i hi => off i x y t (ex i hi)), add_zero]
      exact ⟨hy, by linarith [show 0 ≤ dist y x from dist_nonneg]⟩
  · intro i hi x hx y
    change H (x, y, 0) ∈ K
    rw [active i hi x (by rw [hx]; exact zero_ne_one), hx, max_self]
    exact h0 i y

/-- A partial ambient extension of a self-map homotopic to the identity,
with control of displacement on K. -/
def Processing (K : Set (J → ℝ)) (ε : ℝ) (A : Set (J → ℝ)) : Prop :=
  ∃ g : C(J → ℝ, J → ℝ), ∃ f : C(↥K, ↥K),
    (∀ x : K, (f x).val = g x.val) ∧ ContinuousMap.Homotopic f (ContinuousMap.id K) ∧
    (∀ x ∈ K, dist (g x) x < ε) ∧ ∀ x ∈ K, x ∈ A → ∀ᶠ z in 𝓝 x, g z ∈ K

theorem process_more {A B : Set (J → ℝ)} {δ ε : ℝ} (old : Processing K δ A)
    (H : C((J → ℝ) × (J → ℝ) × unitInterval, J → ℝ))
    (endpt : ∀ x y, H (x, y, 1) = y)
    (move : ∀ x y, y ∈ K → dist y x < δ → ∀ t,
        H (x, y, t) ∈ K ∧ dist (H (x, y, t)) x < ε)
    (hit : ∀ x ∈ B, ∀ᶠ z in 𝓝 x, ∀ y, H (z, y, 0) ∈ K) :
    Processing K ε (A ∪ B) := by
  obtain ⟨g, f, eq, hom, near, good⟩ := old
  have mem (x : K) : g x.val ∈ K := (eq x) ▸ (f x).property
  let h := fun z : unitInterval × ↥K => (⟨H (z.2.val, g z.2.val, z.1),
    (move _ _ (mem z.2) (near _ z.2.property) z.1).1⟩ : K)
  have ch : Continuous h := by unfold h; fun_prop
  let f' : C(↥K, ↥K) := ⟨fun x => h (0, x), ch.comp (continuous_const.prodMk continuous_id)⟩
  have hom' : ContinuousMap.Homotopic f' f := by
    refine ⟨⟨⟨h, ch⟩, fun _ => rfl, fun x => ?_⟩⟩
    exact Subtype.ext ((endpt _ _).trans (eq x).symm)
  let g' : C(J → ℝ, J → ℝ) := ⟨fun x => H (x, g x, 0), by fun_prop⟩
  refine ⟨g', f', fun _ => rfl, hom'.trans hom, ?_, ?_⟩
  · intro x hx
    exact (move _ _ (mem ⟨x, hx⟩) (near x hx) 0).2
  · intro x hx hAB
    rcases hAB with ha | hb
    · have ev : ∀ᶠ z in 𝓝 x, dist (g z) z < δ :=
        (g.continuous.dist continuous_id).continuousAt.eventually (gt_mem_nhds (near x hx))
      filter_upwards [good x hx ha, ev] with z hz hδ
      exact (move z _ hz hδ 0).1
    · filter_upwards [hit x hb] with z hz
      exact hz (g z)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.latticeColor
#print axioms KingDimcaExperiment.latticePoint
#print axioms KingDimcaExperiment.lattice_near
#print axioms KingDimcaExperiment.lattice_unique
#print axioms KingDimcaExperiment.colored_patches
#print axioms KingDimcaExperiment.patch_step
#print axioms KingDimcaExperiment.Processing
#print axioms KingDimcaExperiment.process_more
