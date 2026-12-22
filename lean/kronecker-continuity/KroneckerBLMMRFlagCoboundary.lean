import KroneckerBLMMRFlagDimensions

/-!
# Filtered changes of splitting

In adapted bases, a change of splitting is a pair of filtered maps.
The pair is encoded by its entries on the two arms. In every matrix
the input label comes first and the output label second. The map used
in Equation (8) of the flag proof notes linked from ../BLMMR-PRIMITIVE.md is written here after splitting the flags.
The kernel calculation makes no stability assumption.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open scoped BigOperators

abbrev Changes (S T : Finset Label) := ↥(allowed S T) → ℂ
abbrev Blocks (m : ℕ) (S T : Finset Label) :=
  Fin m → ↥(part true S) → ↥(part false T) → ℂ

variable {m : ℕ} {S T : Finset Label}

/-- Extend a filtered matrix by zero outside the permitted positions. -/
def changeEntry (f : Changes S T) (i j : Label) : ℂ :=
  if h : (i,j) ∈ allowed S T then f ⟨(i,j), h⟩ else 0

theorem changeEntry_allowed (f : Changes S T) {i j : Label}
    (h : (i,j) ∈ allowed S T) : changeEntry f i j = f ⟨(i,j), h⟩ := by
  rw [changeEntry, dite_eq_left h]

theorem changeEntry_zero (f : Changes S T) {i j : Label}
    (h : i.1 ≠ j.1 ∨ i.2 < j.2) : changeEntry f i j = 0 := by
  have hn : (i,j) ∉ allowed S T := by
    intro hp
    have he : i.1 = j.1 ∧ j.2 ≤ i.2 := (Finset.mem_filter.mp hp).2
    exact h.elim (fun hne => hne he.1) (fun ht => (not_lt.mpr he.2) ht)
  rw [changeEntry, dite_eq_right hn]

theorem changeEntry_eq_zero_iff (f : Changes S T) :
    (∀ i j, changeEntry f i j = 0) ↔ f = 0 := by
  constructor
  · intro h
    funext x
    obtain ⟨⟨i,j⟩,hx⟩ := x
    exact (changeEntry_allowed f hx).symm.trans (h i j)
  · rintro rfl i j
    by_cases h : (i,j) ∈ allowed S T <;> simp [changeEntry, h]

private theorem changeEntry_add (f g : Changes S T) (i j : Label) :
    changeEntry (f+g) i j = changeEntry f i j + changeEntry g i j := by
  by_cases h : (i,j) ∈ allowed S T <;> simp [changeEntry, h]

private theorem changeEntry_smul (a : ℂ) (f : Changes S T) (i j : Label) :
    changeEntry (a • f) i j = a * changeEntry f i j := by
  by_cases h : (i,j) ∈ allowed S T <;> simp [changeEntry, h, smul_eq_mul]

/-- For each arrow, the new off-diagonal block differs from the old
one by C composed with the source change minus the sink change composed
with A. Both intermediate index sets can be empty. -/
def coboundary (A : Blocks m S S) (C : Blocks m T T) :
    Changes S T →ₗ[ℂ] Blocks m S T where
  toFun f e i j :=
    (∑ k : ↥(part true T), C e k j * changeEntry f i.val k.val) -
    (∑ k : ↥(part false S), changeEntry f k.val j.val * A e i k)
  map_add' f g := by
    funext e i j
    simp only [Pi.add_apply, changeEntry_add, add_mul, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a f := by
    funext e i j
    simp only [RingHom.id_apply, Pi.smul_apply, changeEntry_smul, smul_eq_mul,
      mul_sub, Finset.mul_sum]
    refine congrArg₂ (fun x y : ℂ => x - y) ?_ ?_
    · apply Finset.sum_congr rfl
      intro k _
      exact mul_left_comm _ _ _
    · apply Finset.sum_congr rfl
      intro k _
      exact mul_assoc _ _ _

variable (A : Blocks m S S) (C : Blocks m T T)

theorem coboundary_apply (f : Changes S T) (e : Fin m)
    (i : ↥(part true S)) (j : ↥(part false T)) :
    coboundary A C f e i j =
      (∑ k : ↥(part true T), C e k j * changeEntry f i.val k.val) -
      (∑ k : ↥(part false S), changeEntry f k.val j.val * A e i k) := rfl

/-- The two filtered matrices commute with each of the m arrows. -/
def Intertwines (f : Changes S T) : Prop :=
  ∀ (e : Fin m) (i : ↥(part true S)) (j : ↥(part false T)),
    (∑ k : ↥(part true T), C e k j * changeEntry f i.val k.val) =
    (∑ k : ↥(part false S), changeEntry f k.val j.val * A e i k)

theorem coboundary_eq_zero_iff (f : Changes S T) :
    coboundary A C f = 0 ↔ Intertwines A C f := by
  constructor
  · intro h e i j
    have he := congrFun (congrFun (congrFun h e) i) j
    simpa only [coboundary_apply, Pi.zero_apply, sub_eq_zero] using he
  · intro h
    funext e i j
    simp only [coboundary_apply, Pi.zero_apply, h e i j, sub_self]

theorem coboundary_injective_iff :
    Function.Injective (coboundary A C) ↔
      ∀ f : Changes S T, Intertwines A C f → f = 0 := by
  constructor
  · intro hinj f hf
    apply hinj
    rw [map_zero]
    exact (coboundary_eq_zero_iff A C f).mpr hf
  · intro h f g hfg
    have hz : coboundary A C (f-g) = 0 := by rw [map_sub, hfg, sub_self]
    exact sub_eq_zero.mp (h _ ((coboundary_eq_zero_iff A C (f-g)).mp hz))

/-- The two triangular changes of basis give the arrow relation precisely
when the two blocks differ by this coboundary. -/
theorem change_of_splitting_iff (U V : Blocks m S T) (f : Changes S T) :
    V = U + coboundary A C f ↔
      ∀ (e : Fin m) (i : ↥(part true S)) (j : ↥(part false T)),
        V e i j + (∑ k : ↥(part false S), changeEntry f k.val j.val * A e i k) =
        U e i j + (∑ k : ↥(part true T), C e k j * changeEntry f i.val k.val) := by
  constructor
  · intro h e i j
    rw [h, Pi.add_apply, Pi.add_apply, Pi.add_apply, coboundary_apply,
      ← add_sub_assoc, sub_add_cancel]
  · intro h
    funext e i j
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, coboundary_apply, ← add_sub_assoc]
    exact eq_sub_iff_add_eq.mpr (h e i j)

end BLMMRPrimitive.Flags
end
