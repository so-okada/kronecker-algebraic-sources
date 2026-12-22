import KroneckerRWGradedModuli
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Combine the spaces in one fibre of the degree projection. The finite
sum used to count dimensions includes all occupied degrees at every vertex. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open Module KroneckerFiniteQuiverHom
open scoped DirectSum
attribute [local instance] Classical.decEq Classical.propDecidable
variable {V : Type} (d : V × ℤ →₀ ℕ) (δ : V → ℕ)

abbrev Fibre (v : V) (n : ℤ) := Space (d (v,n))
abbrev Blocks (v : V) := ⨁ n : ℤ, Fibre d v n
abbrev Layout := ∀ v, Blocks d v ≃ₗ[ℂ] Space (δ v)
def occupiedDegrees := d.support.image Prod.snd

abbrev Truncated (v : V) := ⨁ n : ↥(occupiedDegrees d), Fibre d v n.val

def expand (v : V) : Truncated d v →ₗ[ℂ] Blocks d v :=
  DirectSum.toModule ℂ _ _ fun n => DirectSum.lof ℂ ℤ (Fibre d v) n.val

def compress (v : V) : Blocks d v →ₗ[ℂ] Truncated d v :=
  DirectSum.toModule ℂ _ _ fun n => if hn : n ∈ occupiedDegrees d then
    DirectSum.lof ℂ _ (fun i : ↥(occupiedDegrees d) => Fibre d v i.val) ⟨n,hn⟩ else 0

theorem expand_compress (v : V) :
    (expand d v).comp (compress d v) = LinearMap.id := by
  apply DirectSum.linearMap_ext ℂ
  intro n
  apply LinearMap.ext
  intro x
  by_cases hn : n ∈ occupiedDegrees d
  · simp only [expand, compress, LinearMap.comp_apply, DirectSum.toModule_lof,
      dite_eq_left hn, LinearMap.id_apply]
  · have hz : d (v,n) = 0 := Finsupp.notMem_support_iff.mp
      (fun h => hn (Finset.mem_image_of_mem Prod.snd h))
    have he : x = 0 := by
      funext i
      exact Fin.elim0 (hz ▸ i)
    rw [he,map_zero,map_zero]

theorem compress_expand (v : V) :
    (compress d v).comp (expand d v) = LinearMap.id := by
  apply DirectSum.linearMap_ext ℂ
  intro n
  apply LinearMap.ext
  intro x
  simp only [expand, compress, LinearMap.comp_apply, DirectSum.toModule_lof,
    dite_eq_left n.property, LinearMap.id_apply]

def blockEquiv (v : V) : Blocks d v ≃ₗ[ℂ] Truncated d v where
  toLinearMap := compress d v
  invFun := expand d v
  left_inv x := LinearMap.congr_fun (expand_compress d v) x
  right_inv x := LinearMap.congr_fun (compress_expand d v) x

variable [Fintype V]

theorem fibre_sum (v : V) : ∑ n ∈ occupiedDegrees d, d (v,n) = d.mapDomain Prod.fst v := by
  have hs : d.support ⊆ Finset.univ ×ˢ occupiedDegrees d :=
    fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image_of_mem Prod.snd hp⟩
  rw [Finsupp.mapDomain_apply, Finsupp.sum_of_support_subset d hs _
    (by intro i _; simp), Finset.sum_product]
  simp [Finsupp.single_apply]

def layout (h : ∀ v, d.mapDomain Prod.fst v = δ v) : Layout d δ := fun v =>
  let e := DirectSum.linearEquivFunOnFintype ℂ _ (fun n : ↥(occupiedDegrees d) => Fibre d v n.val)
  ((blockEquiv d v).trans e).trans (LinearEquiv.ofFinrankEq _ _ (by
    rw [← e.finrank_eq, Module.finrank_directSum, Finset.univ_eq_attach]
    simp only [Fibre, Space, Module.finrank_pi, Fintype.card_fin]
    exact (Finset.sum_attach (occupiedDegrees d) (fun n => d (v,n))).trans
      ((fibre_sum d v).trans (h v))))

end TorusLocalization
