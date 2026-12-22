import KroneckerAllMPublishedDatum
import Mathlib.LinearAlgebra.Determinant
/-! Direct sums of the vertex spaces indexed by any finite type. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Bipartite
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
variable {I : Type} [Fintype I]
attribute [local instance] Classical.decEq

abbrev Dim (m : ℕ) := Fin m → ℕ
def total (d : I → ℕ) := ∑ i, d i
abbrev Blocks (d : I → ℕ) := ∀ i, Space (d i)
variable (d : I → ℕ)

def idx : (Σ i, Fin (d i)) ≃ Fin (total d) :=
  Fintype.equivOfCardEq (by simp [total,Fintype.card_sigma])

def join : Blocks d ≃ₗ[ℂ] Space (total d) where
  toFun x k := x ((idx d).symm k).1 ((idx d).symm k).2
  invFun y i j := y (idx d ⟨i,j⟩)
  left_inv x := by
    funext i j
    exact congrArg (fun p : Σ i, Fin (d i) => x p.1 p.2) ((idx d).symm_apply_apply ⟨i,j⟩)
  right_inv y := by funext k; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cut (i : I) : Space (total d) →ₗ[ℂ] Space (d i) :=
  (LinearMap.proj i).comp (join d).symm.toLinearMap

def put (i : I) : Space (d i) →ₗ[ℂ] Space (total d) :=
  (join d).toLinearMap.comp (LinearMap.single ℂ (fun i => Space (d i)) i)

@[simp] theorem cut_join (i : I) (x : Blocks d) : cut d i (join d x) = x i := by
  simp [cut]

@[simp] theorem cut_put (i : I) (x : Space (d i)) : cut d i (put d i x) = x := by
  simp [put]

theorem cut_put_ne {i j : I} (h : i ≠ j) (x : Space (d j)) :
    cut d i (put d j x) = 0 := by simp [put,h]

theorem ext_cut {x y : Space (total d)} (h : ∀ i, cut d i x = cut d i y) : x = y :=
  (join d).symm.injective (funext h)

theorem put_inj (i : I) : Function.Injective (put d i) :=
  Function.LeftInverse.injective (cut_put d i)

def sourceParts (U : Submodule ℂ (Space (total d))) (i : I) := U.map (cut d i)
def sinkParts (W : Submodule ℂ (Space (total d))) (i : I) := W.comap (put d i)

theorem source_bound (U : Submodule ℂ (Space (total d))) :
    finrank ℂ U ≤ ∑ i, finrank ℂ (sourceParts d U i) := by
  let f : U →ₗ[ℂ] (∀ i, sourceParts d U i) :=
    LinearMap.pi fun i => ((cut d i).comp U.subtype).codRestrict _ fun x =>
      ⟨x,x.property,rfl⟩
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply ext_cut d
    intro i
    exact congrArg Subtype.val (congrFun he i)
  simpa only [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hi

theorem sink_bound (W : Submodule ℂ (Space (total d))) :
    (∑ i, finrank ℂ (sinkParts d W i)) ≤ finrank ℂ W := by
  let V := ∀ i, sinkParts d W i
  let f : V →ₗ[ℂ] Space (total d) :=
    ∑ i, (put d i).comp ((sinkParts d W i).subtype.comp (LinearMap.proj i))
  have hf (x : V) : f x ∈ W := by
    unfold f
    rw [LinearMap.sum_apply]
    exact W.sum_mem fun i _ => (x i).property
  have hc (x : V) (i : I) : cut d i (f x) = (x i).val := by
    unfold f
    rw [LinearMap.sum_apply,map_sum,Finset.sum_eq_single i]
    · exact cut_put d i _
    · intro j _ h
      exact cut_put_ne d h.symm _
    · simp
  have hi : Function.Injective (f.codRestrict W hf) := by
    intro x y he
    have h : f x = f y := congrArg Subtype.val he
    funext i
    apply Subtype.ext
    rw [← hc,← hc,h]
  simpa only [V,Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hi

end Reineke.Bipartite
