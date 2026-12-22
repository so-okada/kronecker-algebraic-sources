import KroneckerReinekeBipartitePack

/-! Numerical stability of the padded representation, including mixed
subspaces that need not split over the original vertices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Bipartite
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
variable {m : ℕ}
open KroneckerReflectionPairModel
variable {s t : Dim m}

open KroneckerReflectionPairSubrepresentations

private theorem numeric {a b u w x y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hu : u ≤ x) (hw : y ≤ w) (hx : x ≤ a) (hy : w ≤ b)
    (hn : 0 < u+w) (hp : u+w < a+b) (P : Prop)
    (H : 0 < x+y → x+y < a+b →
      (b:ℤ)*x - (a:ℤ)*y < 0 ∨ P ∧ (b:ℤ)*x - (a:ℤ)*y ≤ 0) :
    (b:ℤ)*u - (a:ℤ)*w < 0 ∨ P ∧ (b:ℤ)*u - (a:ℤ)*w ≤ 0 := by
  by_cases h0 : 0 < x+y
  · by_cases hf : x+y < a+b
    · have le : (b:ℤ)*u - (a:ℤ)*w ≤ (b:ℤ)*x - (a:ℤ)*y :=
        sub_le_sub (by exact_mod_cast Nat.mul_le_mul_left b hu)
          (by exact_mod_cast Nat.mul_le_mul_left a hw)
      rcases H h0 hf with h | ⟨h,h'⟩
      · exact .inl (lt_of_le_of_lt le h)
      · exact .inr ⟨h,le.trans h'⟩
    left
    have he : w = b := by omega
    have hl : u < a := by omega
    rw [he,sub_neg,mul_comm (a:ℤ)]
    exact_mod_cast Nat.mul_lt_mul_of_pos_left hl hb
  left
  have he : u = 0 := by omega
  have hl : 0 < w := by omega
  rw [he,Nat.cast_zero,mul_zero,sub_neg]
  positivity

variable {M : Fam (data s t)} (hs : 0 < total s) (ht : 0 < total t)
include hs ht

theorem test (P : Prop)
    (H : ∀ S : Subrep (rep (data s t) M), 0 < size S →
      size S < ∑ v, (data s t).dimension v →
      weight (data s t).weight S < 0 ∨ P ∧ weight (data s t).weight S ≤ 0)
    (U : Submodule ℂ (Space (total s))) (W : Submodule ℂ (Space (total t)))
    (hi : PairInvariant (arrows M) U W)
    (hn : 0 < finrank ℂ U + finrank ℂ W)
    (hp : finrank ℂ U + finrank ℂ W < total s + total t) :
    (total t:ℤ)*finrank ℂ U - (total s:ℤ)*finrank ℂ W < 0 ∨
      P ∧ (total t:ℤ)*finrank ℂ U - (total s:ℤ)*finrank ℂ W ≤ 0 := by
  refine numeric hs ht (source_bound s U) (sink_bound t W) ?_ ?_ hn hp P ?_
  rotate_left 2
  · have h := H (splitSub M U W hi)
    rw [split_size,split_weight,dim_sum] at h
    exact h
  · exact Finset.sum_le_sum fun i _ => by simpa [Space] using (sourceParts s U i).finrank_le
  · simpa [Space] using W.finrank_le

theorem stable_pack (h : Stable (data s t).weight (rep (data s t) M)) :
    Stable (K s t).weight (rep (K s t) (pack M)) := by
  apply (KroneckerReflectionPairStability.stable_iff (arrows M)).mpr
  intro U W hi hn hp
  exact (test (M := M) hs ht False (fun S h₁ h₂ => .inl (h.2 S h₁ h₂)) U W hi hn hp).resolve_right
    (fun e => e.1)

theorem semi_pack (h : Semistable (data s t).weight (rep (data s t) M)) :
    Semistable (K s t).weight (rep (K s t) (pack M)) := by
  refine ⟨KroneckerAllMPublishedDatum.balanced _ _ _,?_⟩
  change ∀ S : Subrep (KroneckerReflectionPairModel.toRepresentation (arrows M)), _
  intro S hn hp
  have e : (∑ v, (K s t).dimension v) = total s + total t := by
    change (∑ v : Fin 2, KroneckerCanonicalKroneckerModuli.dimension (total s) (total t) v) = _
    simp [Fin.sum_univ_two,KroneckerCanonicalKroneckerModuli.dimension]
  rw [subrep_size] at hn
  rw [e,subrep_size] at hp
  change weight (KroneckerCanonicalKroneckerModuli.character (total s) (total t)) S ≤ 0
  rw [subrep_weight]
  exact (test (M := M) hs ht True (fun T h₁ h₂ => .inr ⟨trivial,h.2 T h₁ h₂⟩)
    (S.space 0) (S.space 1) S.invariant hn hp).elim le_of_lt And.right
end Reineke.Bipartite
