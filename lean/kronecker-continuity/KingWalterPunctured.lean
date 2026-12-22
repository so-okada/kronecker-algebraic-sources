import KingWalterMayerVietoris
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Prod

/-!
Euler characteristics of complements of linear sections in convex sets.
A cut by one real equation replaces the old Euler characteristic e by 2 − e.
This gives zero for a nonvanishing test on any number of free complex coordinates.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace KingWalterExperiment
variable {E ι : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]

theorem convex_euler {B : Set E} (hb : Convex ℝ B) (hne : B.Nonempty) :
    HasEuler B 1 := by
  let := hb.contractibleSpace hne
  exact contractible_euler B

def cuts (f : ι → E → ℝ) (s : Finset ι) : Set E := {x | ∃ i ∈ s, f i x ≠ 0}

omit [AddCommGroup E] [Module ℝ E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
theorem cuts_open {f : ι → E → ℝ} (hc : ∀ i, Continuous (f i)) (s : Finset ι) :
    IsOpen (cuts f s) := by
  have he : cuts f s = ⋃ i ∈ s, {x | f i x ≠ 0} := by
    ext x
    simp [cuts]
  rw [he]
  exact isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_ne_fun (hc i) continuous_const

def freeCoordinates (f : ι → E → ℝ) (s : Finset ι) (B : Set E) : Prop :=
  ∀ a : ι → ℝ, ∃ x ∈ B, ∀ i ∈ s, f i x = a i

theorem cut_euler (f : ι → E → ℝ) (hc : ∀ i, Continuous (f i))
    (hl : ∀ i, IsLinearMap ℝ (f i)) (s : Finset ι)
    (B : Set E) (hb : Convex ℝ B) (hf : freeCoordinates f s B) :
    HasEuler (B ∩ cuts f s : Set E) (1 - (-1 : ℤ)^s.card) := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty =>
    have he : cuts f ∅ = ∅ := by ext; simp [cuts]
    rw [he, Set.inter_empty, Finset.card_empty, pow_zero, sub_self]
    exact empty_euler _
  | @insert i s hi ih =>
    let L : Set E := {x | f i x < 0}
    let R : Set E := {x | 0 < f i x}
    have hoL : IsOpen L := isOpen_lt (hc i) continuous_const
    have hoR : IsOpen R := isOpen_lt continuous_const (hc i)
    have hd : ∀ x ∈ L, x ∉ R := fun x hx hy => (show f i x < 0 from hx).not_gt hy
    have hbL : Convex ℝ (B ∩ L) := hb.inter (convex_halfSpace_lt (hl i) 0)
    have hbR : Convex ℝ (B ∩ R) := hb.inter (convex_halfSpace_gt (hl i) 0)
    have hs : freeCoordinates f s B := by
      intro a
      obtain ⟨x, hx, hy⟩ := hf a
      exact ⟨x, hx, fun j hj => hy j (Finset.mem_insert_of_mem hj)⟩
    have hslice (c : ℝ) (A : Set E) (hA : ∀ x, f i x = c → x ∈ A) :
        freeCoordinates f s (B ∩ A) := by
      intro a
      obtain ⟨x, hx, hy⟩ := hf (Function.update a i c)
      refine ⟨x, ⟨hx, hA x ?_⟩, fun j hj => ?_⟩
      · simpa using hy i (Finset.mem_insert_self _ _)
      · have hji : j ≠ i := by rintro rfl; exact hi hj
        simpa only [Function.update_of_ne hji] using hy j (Finset.mem_insert_of_mem hj)
    have hfL := hslice (-1) L (fun x h => show f i x < 0 by rw [h]; exact neg_one_lt_zero)
    have hfR := hslice 1 R (fun x h => show 0 < f i x by rw [h]; exact zero_lt_one)
    have hL := convex_euler hbL (let ⟨x, hx, _⟩ := hfL 0; ⟨x, hx⟩)
    have hR := convex_euler hbR (let ⟨x, hx, _⟩ := hfR 0; ⟨x, hx⟩)
    have hlr := relative_disjoint_euler hoL hoR hd hL hR
    have hLi : HasEuler ((B ∩ cuts f s) ∩ L : Set E) (1 - (-1 : ℤ)^s.card) := by
      rw [Set.inter_right_comm]
      exact ih _ hbL hfL
    have hRi : HasEuler ((B ∩ cuts f s) ∩ R : Set E) (1 - (-1 : ℤ)^s.card) := by
      rw [Set.inter_right_comm]
      exact ih _ hbR hfR
    have hboth := relative_disjoint_euler hoL hoR hd hLi hRi
    rw [Set.inter_assoc] at hboth
    have he : cuts f (insert i s) = cuts f s ∪ (L ∪ R) := by
      ext x
      simp only [cuts, Set.mem_ofPred_eq, Finset.exists_mem_insert, Set.mem_union, L, R]
      rw [← ne_iff_lt_or_gt, or_comm]
    rw [he, Finset.card_insert_of_notMem hi, pow_succ,
      show (1 : ℤ) - (-1)^s.card * -1 =
        (1 - (-1)^s.card) + (1 + 1) - ((1 - (-1)^s.card) + (1 - (-1)^s.card)) by ring]
    exact relative_union_euler (cuts_open hc s) (hoL.union hoR) (ih _ hb hs) hlr hboth

variable {m : ℕ}

def affineSlice (i : Fin m) : Set (Fin m → ℂ) := {z | z i = 1}

theorem affineSlice_convex (i : Fin m) : Convex ℝ (affineSlice i) := by
  intro x hx y hy a b _ _ hab
  change a • x i + b • y i = (1 : ℂ)
  rw [show x i = 1 from hx, show y i = 1 from hy, ← add_smul, hab, one_smul]

theorem affineSlice_euler (i : Fin m) : HasEuler (affineSlice i) 1 :=
  convex_euler (affineSlice_convex i) ⟨fun _ => 1, rfl⟩

def realCoordinate (j : Fin m × Bool) (z : Fin m → ℂ) : ℝ :=
  if j.2 then (z j.1).re else (z j.1).im

theorem realCoordinate_linear (j : Fin m × Bool) : IsLinearMap ℝ (realCoordinate j) := by
  rcases j with ⟨j, _ | _⟩ <;> constructor <;> intros <;> simp [realCoordinate]

theorem realCoordinate_continuous (j : Fin m × Bool) : Continuous (realCoordinate j) := by
  rcases j with ⟨j, _ | _⟩
  · exact Complex.continuous_im.comp (continuous_apply j)
  · exact Complex.continuous_re.comp (continuous_apply j)

def previous (s : Finset (Fin m)) : Set (Fin m → ℂ) := {z | ∃ j ∈ s, z j ≠ 0}

theorem overlap_euler (i : Fin m) (s : Finset (Fin m)) (hi : i ∉ s) :
    HasEuler (affineSlice i ∩ previous s : Set (Fin m → ℂ)) 0 := by
  let T := s ×ˢ (Finset.univ : Finset Bool)
  have hf : freeCoordinates realCoordinate T (affineSlice i) := by
    intro a
    let z : Fin m → ℂ := fun j => if j = i then 1 else ⟨a (j, true), a (j, false)⟩
    refine ⟨z, show z i = 1 by simp [z], ?_⟩
    rintro ⟨j, b⟩ hj
    have hji : j ≠ i := by rintro rfl; exact hi (Finset.mem_product.mp hj).1
    cases b <;> simp [realCoordinate, z, hji]
  have he : cuts realCoordinate T = previous s := by
    ext z
    constructor
    · rintro ⟨⟨j, b⟩, hj, hz⟩
      refine ⟨j, (Finset.mem_product.mp hj).1, fun h => hz ?_⟩
      simp [realCoordinate, h]
    · rintro ⟨j, hj, hz⟩
      by_cases hr : (z j).re = 0
      · refine ⟨(j, false), Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩, ?_⟩
        exact fun h => hz (Complex.ext hr h)
      · exact ⟨(j, true), Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩, hr⟩
  have hc : T.card = s.card * 2 := by simp [T]
  have h := cut_euler realCoordinate realCoordinate_continuous realCoordinate_linear T
    (affineSlice i) (affineSlice_convex i) hf
  rw [he, hc, mul_comm, pow_mul, neg_one_sq, one_pow, sub_self] at h
  exact h

end KingWalterExperiment
