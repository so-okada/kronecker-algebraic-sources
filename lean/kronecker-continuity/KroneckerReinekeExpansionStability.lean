import KroneckerReinekeExpansionParts

/-! Preservation of numerical stability and semistability under the
expansion to a square Kronecker dimension vector. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Expansion
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
open Reineke.Bipartite
attribute [local instance] Classical.decEq

open KroneckerReflectionPairModel KroneckerReflectionPairSubrepresentations
variable (D : Datum)
private theorem proper_part (x : D.V → ℕ) (hx : x ≤ D.dimension)
    (hz : x ≠ 0) (hf : x ≠ D.dimension) :
    0 < ∑ v, x v ∧ (∑ v, x v) < ∑ v, D.dimension v := by
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hz
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hf
  exact ⟨lt_of_lt_of_le (Nat.pos_of_ne_zero hv)
    (Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)),
    Finset.sum_lt_sum (fun i _ => hx i) ⟨w,Finset.mem_univ _,lt_of_le_of_ne (hx w) hw⟩⟩

variable {D} (hz : Nonzero D) (hb : Balanced D) {M : Fam D}
include hz hb

theorem test (P : Prop)
    (H : ∀ Z : Subrep (rep D M), 0 < size Z →
      size Z < ∑ v, D.dimension v → weight D.weight Z < 0 ∨ P ∧ weight D.weight Z ≤ 0)
    (U : Submodule ℂ (S D)) (W : Submodule ℂ (T D))
    (hi : PairInvariant (arrows D M) U W)
    (hn : 0 < finrank ℂ U + finrank ℂ W)
    (hp : finrank ℂ U + finrank ℂ W < total (L D) + total (R D)) :
    (total (R D):ℤ)*finrank ℂ U - (total (L D):ℤ)*finrank ℂ W < 0 ∨
      P ∧ (total (R D):ℤ)*finrank ℂ U - (total (L D):ℤ)*finrank ℂ W ≤ 0 := by
  have hu := upper D U
  have hw := lower D W
  have hxy : xdim D U ≤ ydim D W :=
    fun v => Submodule.finrank_mono (inside D M U W hi v)
  have hsq := square D hb
  rw [← (congrArg (fun n : ℕ => (n:ℤ)) hsq : (total (L D):ℤ) = (total (R D):ℤ)),← mul_sub]
  have hpos : (0:ℤ) < total (L D) := by exact_mod_cast positive D hz
  by_cases hlt : finrank ℂ U < finrank ℂ W
  · exact .inl (mul_neg_of_pos_of_neg hpos (sub_neg.mpr (by exact_mod_cast hlt)))
  have he : xdim D U = ydim D W := by
    by_contra hne
    exact hlt (lt_of_le_of_lt hu ((loss D _ _ hxy (x_le D U) hne).trans_le hw))
  have nz : xdim D U ≠ 0 := by
    intro e
    rw [e] at hu
    rw [show amount D (left D) 0 = 0 by simp [amount]] at hu
    omega
  have nf : xdim D U ≠ D.dimension := by
    intro e
    rw [← he,e,← total_eq] at hw
    change total (R D) ≤ finrank ℂ W at hw
    omega
  have hh := proper_part D _ (x_le D U) nz nf
  have h := H (subobject D M U W hi he) hh.1 hh.2
  have bound : (finrank ℂ U : ℤ) - finrank ℂ W ≤
      weight D.weight (subobject D M U W hi he) := by
    change _ ≤ ∑ v, D.weight v * (xdim D U v : ℤ)
    rw [← gap,he]
    rw [he] at hu
    exact sub_le_sub (by exact_mod_cast hu) (by exact_mod_cast hw)
  rcases h with h | ⟨h,h'⟩
  · exact .inl (mul_neg_of_pos_of_neg hpos (lt_of_le_of_lt bound h))
  · exact .inr ⟨h,mul_nonpos_of_nonneg_of_nonpos hpos.le (bound.trans h')⟩

theorem stable (h : Stable D.weight (rep D M)) :
    Stable (target D).weight (rep (target D) (pack D M)) := by
  apply (KroneckerReflectionPairStability.stable_iff (arrows D M)).mpr
  intro U W hi hn hp
  exact (test (M := M) hz hb False (fun Z hn hp => .inl (h.2 Z hn hp))
    U W hi hn hp).resolve_right (fun e => e.1)

theorem semi (h : Semistable D.weight (rep D M)) :
    Semistable (target D).weight (rep (target D) (pack D M)) := by
  refine ⟨KroneckerAllMPublishedDatum.balanced _ _ _,?_⟩
  change ∀ Z : Subrep (KroneckerReflectionPairModel.toRepresentation (arrows D M)), _
  intro Z hn hp
  have e : (∑ v, (target D).dimension v) = total (L D) + total (R D) := by
    change (∑ v : Fin 2, KroneckerCanonicalKroneckerModuli.dimension (total (L D)) (total (R D)) v) = _
    simp [Fin.sum_univ_two,KroneckerCanonicalKroneckerModuli.dimension]
  rw [subrep_size] at hn
  rw [e,subrep_size] at hp
  change weight (KroneckerCanonicalKroneckerModuli.character (total (L D)) (total (R D))) Z ≤ 0
  rw [subrep_weight]
  exact (test (M := M) hz hb True (fun T h₁ h₂ => .inr ⟨trivial,h.2 T h₁ h₂⟩)
    (Z.space 0) (Z.space 1) Z.invariant hn hp).elim le_of_lt And.right

end Reineke.Expansion
