import KroneckerReflectionPairStability

/-! Proposition 2.35 (`prop:frame`, p. 35), proof of Claim 2.
For source dimension `b` and target dimension `a` with `b > a ≥ 2`, compare
the proper-source test of Reineke–Weist, §12, with stability on invariant
pairs. The hyperplane argument handles the full source independently of
any Euler characteristic identity. -/

noncomputable section
set_option autoImplicit false
namespace KroneckerRWStabilityCriterion
open Module KroneckerFiniteQuiverHom KroneckerCanonicalKroneckerModuli
open KroneckerReflectionPairModel

variable {m a b : ℕ} (R : PairRep m b a)

/-- The sum of the arrow images of a source subspace. -/
def imageSpan (U : Submodule ℂ (Space b)) : Submodule ℂ (Space a) :=
  ⨆ i, U.map (R i)

/-- The image sum is the least target compatible with the given source. -/
theorem imageSpan_le_iff (U : Submodule ℂ (Space b)) (W : Submodule ℂ (Space a)) :
    imageSpan R U ≤ W ↔ PairInvariant R U W := by
  constructor
  · intro h i x hx
    have hi : U.map (R i) ≤ imageSpan R U := le_iSup (fun j => U.map (R j)) i
    exact h (hi (Submodule.mem_map.mpr ⟨x, hx, rfl⟩))
  · intro h
    apply iSup_le
    intro i y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact h i x hx

/-- The strict inequality on nonzero proper source subspaces. -/
def properSourceTest : Prop :=
  ∀ U : Submodule ℂ (Space b), 0 < finrank ℂ U → finrank ℂ U < b →
    (a : ℤ) * (finrank ℂ U : ℤ) < (b : ℤ) * (finrank ℂ (imageSpan R U) : ℤ)

/-- A full source cannot have a proper target. A hyperplane has dimension
`b - 1`, and `a * (b - 1) > b * (a - 1)` when `a < b`. -/
theorem pairStable_iff (ha : 2 ≤ a) (hab : a < b) :
    PairStable R ↔ properSourceTest R := by
  constructor
  · intro h U hpos hlt
    have hle : finrank ℂ (imageSpan R U) ≤ a := by
      simpa [Space] using (imageSpan R U).finrank_le
    exact sub_neg.mp (h U (imageSpan R U) ((imageSpan_le_iff R U _).mp le_rfl)
      (by omega) (by omega))
  · intro h U W inv hn hp
    have bound (V : Submodule ℂ (Space b)) (hVU : V ≤ U)
        (hpos : 0 < finrank ℂ V) (hlt : finrank ℂ V < b) :
        (a : ℤ) * (finrank ℂ V : ℤ) < (b : ℤ) * (finrank ℂ W : ℤ) := by
      have hle : imageSpan R V ≤ W :=
        (imageSpan_le_iff R V W).mpr (fun i x hx => inv i x (hVU hx))
      have hdim : (finrank ℂ (imageSpan R V) : ℤ) ≤ (finrank ℂ W : ℤ) := by
        exact_mod_cast Submodule.finrank_mono hle
      exact lt_of_lt_of_le (h V hpos hlt) (mul_le_mul_of_nonneg_left hdim (Int.natCast_nonneg b))
    apply sub_neg.mpr
    by_cases hz : finrank ℂ U = 0
    · have hw : 0 < finrank ℂ W := by omega
      have hb : 0 < b := by omega
      rw [hz, Nat.cast_zero, mul_zero]
      positivity
    by_cases hlt : finrank ℂ U < b
    · exact bound U le_rfl (by omega) hlt
    have hu : finrank ℂ U = b := by
      have hle : finrank ℂ U ≤ b := by simpa [Space] using U.finrank_le
      omega
    have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa [Space] using hu)
    let L : Space b →ₗ[ℂ] ℂ := LinearMap.proj (⟨0, by omega⟩ : Fin b)
    have hs : Function.Surjective L := fun y => ⟨fun _ => y, rfl⟩
    have hk : finrank ℂ (LinearMap.ker L) + 1 = b := by
      have hr := L.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hs] at hr
      simpa [Space, add_comm] using hr
    have hstrict := bound (LinearMap.ker L) (by rw [htop]; exact le_top) (by omega) (by omega)
    have hd : (finrank ℂ (LinearMap.ker L) : ℤ) + 1 = (b : ℤ) := by omega
    have hw : (finrank ℂ W : ℤ) + 1 ≤ (a : ℤ) := by omega
    have hab' : (a : ℤ) < (b : ℤ) := by omega
    linarith only [hstrict, hab', mul_le_mul_of_nonneg_left hw (Int.natCast_nonneg b),
      congrArg (fun n : ℤ => (a : ℤ) * n) hd]

/-- Stability of the actual two-vertex representation in the manuscript convention. -/
theorem stable_iff (ha : 2 ≤ a) (hab : a < b) :
    Stable (character b a) (toRepresentation R) ↔ properSourceTest R :=
  (KroneckerReflectionPairStability.stable_iff R).trans (pairStable_iff R ha hab)

end KroneckerRWStabilityCriterion
