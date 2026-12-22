import KroneckerBLMMRTowerTail
import KroneckerBLMMRTowerBijective

/-!
# The first remaining jump and its line

Equality on the remaining coordinates means equality modulo the last
prescribed step. Before the first remaining jump the tail of a vector
in the flag is zero. At that jump its tail may be any multiple of the
corresponding coordinate vector.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

variable {R : Finset Label} {K : Cut} {t : Bool} {g : Gauge R}

def First (i : Rest R K t) : Prop :=
  ∀ j : Rest R K t, i.val.val.2 ≤ j.val.val.2

def axis (i : Rest R K t) : Fibre R t := Pi.single i.val 1

def direction (i : Rest R K t) (g : Gauge R) : Rest R K t → ℂ :=
  readTail K (g t (axis i))

theorem read_axis (i : Rest R K t) : readTail K (axis i) = Pi.single i 1 := by
  funext j
  have h : j.val = i.val ↔ j = i := ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  simp only [readTail, axis, Pi.single_apply, h]

private theorem read_zero_cut (hk : K t = 0) (x y : Fibre R t) :
    readTail K x = readTail K y ↔ x = y := by
  refine ⟨?_, fun h => congrArg (readTail K) h⟩
  intro h
  funext j
  have hj : K t ≤ j.val.2 := by rw [hk]; exact Nat.zero_le _
  exact congrFun h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩

private theorem read_pos_cut (hk : K t ≠ 0) (x y : Fibre R t) :
    readTail K x = readTail K y ↔ x - y ∈ stepSpace R t (K t - 1) := by
  rw [mem_stepSpace]
  constructor
  · intro h j hj
    have hj' : K t ≤ j.val.2 := by omega
    let u : Rest R K t := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩⟩
    rw [Pi.sub_apply]
    exact sub_eq_zero.mpr (congrFun h u)
  · intro h
    funext j
    have hj : K t ≤ j.val.val.2 := (Finset.mem_filter.mp j.property).2
    have he := h j.val (by omega)
    rw [Pi.sub_apply] at he
    exact sub_eq_zero.mp he

theorem Keeps.read_eq (hg : Keeps K g) (x y : Fibre R t) :
    readTail K (g t x) = readTail K (g t y) ↔ readTail K x = readTail K y := by
  by_cases hk : K t = 0
  · rw [read_zero_cut hk (g t x) (g t y), read_zero_cut hk x y]
    exact (g t).injective.eq_iff
  · rw [read_pos_cut hk (g t x) (g t y), read_pos_cut hk x y, ← map_sub]
    exact hg t (K t - 1) (by omega) (x - y)

theorem direction_ne (i : Rest R K t) (hg : Keeps K g) : direction i g ≠ 0 := by
  intro hz
  have he : readTail K (g t (axis i)) = readTail K (g t 0) := by
    rw [map_zero]
    exact hz
  have h := (hg.read_eq (axis i) 0).mp he
  rw [read_axis] at h
  have hi := congrFun h i
  rw [Pi.single_eq_same] at hi
  exact one_ne_zero hi

private theorem read_step {k : ℕ} (hk : K t ≤ k) (x : Fibre R t) :
    x ∈ stepSpace R t k ↔ ∀ j : Rest R K t, k < j.val.val.2 → readTail K x j = 0 := by
  rw [mem_stepSpace]
  refine ⟨fun h j => h j.val, ?_⟩
  intro h j hj
  have hj' : K t ≤ j.val.2 := hk.trans hj.le
  exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩⟩ hj

private theorem before_first (i : Rest R K t) (hi : First i) {k : ℕ}
    (hk : K t ≤ k) (hlt : k < i.val.val.2) (x : Fibre R t) :
    x ∈ stepSpace R t k ↔ readTail K x = 0 := by
  rw [read_step hk]
  exact ⟨fun h => funext fun j => h j (hlt.trans_le (hi j)), fun h j _ => congrFun h j⟩

private theorem at_first (i : Rest R K t) (hi : First i) (x : Fibre R t) :
    x ∈ stepSpace R t i.val.val.2 ↔ ∃ c : ℂ, readTail K x = c • (Pi.single i 1 : Rest R K t → ℂ) := by
  have hk : K t ≤ i.val.val.2 := (Finset.mem_filter.mp i.property).2
  rw [read_step hk]
  constructor
  · intro h
    refine ⟨readTail K x i, ?_⟩
    funext j
    by_cases he : j = i
    · subst j
      simp
    · have hlt : i.val.val.2 < j.val.val.2 := by
        apply lt_of_le_of_ne (hi j)
        intro h₂
        have ei : i.val.val.1 = t := (Finset.mem_filter.mp i.val.property).2
        have ej : j.val.val.1 = t := (Finset.mem_filter.mp j.val.property).2
        exact he (Subtype.ext (Subtype.ext (Prod.ext (ej.trans ei.symm) h₂.symm)))
      simp [h j hlt, he]
  · rintro ⟨c,hc⟩ j hj
    have hne : j ≠ i := by
      intro he
      subst j
      exact (lt_irrefl _) hj
    rw [hc]
    simp [hne]

theorem keeps_advance_iff (i : Rest R K t) (hi : First i) (hg : Keeps K g) :
    Keeps (advance K t i.val.val.2) g ↔
      ∃ c : ℂ, c ≠ 0 ∧ direction i g = c • (Pi.single i 1 : Rest R K t → ℂ) := by
  constructor
  · intro ha
    have hx : axis i ∈ stepSpace R t i.val.val.2 :=
      (at_first i hi _).mpr ⟨1, by rw [read_axis, one_smul]⟩
    have hy := (ha t i.val.val.2 (by simp [advance]) (axis i)).mpr hx
    obtain ⟨c,hc⟩ := (at_first i hi _).mp hy
    refine ⟨c, ?_, hc⟩
    intro hz
    rw [hz, zero_smul] at hc
    exact direction_ne i hg hc
  · rintro ⟨c,_,hc⟩ s k hk
    by_cases hs : s = t
    · subst s
      simp only [advance, Function.update_self] at hk
      by_cases h : k < K t
      · exact hg t k h
      refine reflects_step (g t) k ?_
      intro x hx
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | he
      · have hz := (before_first i hi (le_of_not_gt h) hlt x).mp hx
        have hy := (hg.read_eq x 0).mpr hz
        rw [map_zero] at hy
        exact (before_first i hi (le_of_not_gt h) hlt _).mpr hy
      · subst k
        obtain ⟨a,ha⟩ := (at_first i hi x).mp hx
        have heq : readTail K x = readTail K (a • axis i) := by
          change readTail K x = a • readTail K (axis i)
          rw [read_axis]
          exact ha
        have hy := (hg.read_eq x (a • axis i)).mpr heq
        rw [map_smul] at hy
        change readTail K (g t x) = a • direction i g at hy
        apply (at_first i hi _).mpr
        exact ⟨a * c, by rw [hy, hc, smul_smul]⟩
    · exact hg s k (by simpa [advance, hs] using hk)

end BLMMRPrimitive.Flags.Tower
end
