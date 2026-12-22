import KroneckerBLMMRSmoothCompatible
import KingWalterSliceUnique

/-!
# Linear commutation equations on an open locus

The unknown is a change of bases in a vector space V. On the stable
locus a nonzero intertwiner detects equality in the quotient. At a
single point the intertwiners are scalar. We use the same equations
for complete and partial flags.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace BLMMRPrimitive.Flags
open Filter Topology
open scoped ContDiff

variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace X]
    {D : Set E} {q : D → X}

structure OrbitEquations {E : Type} (V : Type) {X : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace X] {D : Set E} (q : D → X) where
  opened : IsOpen D
  projection : IsOpenQuotientMap q
  pair : E × E →L[ℂ] V →L[ℂ] E
  unit : V
  nonzero : unit ≠ 0
  difference : ∀ a b, pair (a,b) unit = a - b
  same : ∀ a b : D, q a = q b ↔ ∃ f : V, f ≠ 0 ∧ pair (a.val,b.val) f = 0
  scalar : ∀ a : D, ∀ f, pair (a.val,a.val) f = 0 → ∃ c : ℂ, f = c • unit
  move : ∀ a b : D, q a = q b → ∃ g : E →L[ℂ] E, g a.val = b.val ∧
    ∀ z : D, ∃ h : g z.val ∈ D, q ⟨g z.val,h⟩ = q z

namespace OrbitEquations

variable [FiniteDimensional ℂ E] (H : OrbitEquations V q) (M : E)

def tangent : V →L[ℂ] E := H.pair (M,M)

def normal (F : E →L[ℂ] V) : E →L[ℂ] E :=
  ContinuousLinearMap.id ℂ E - (H.tangent M).comp F

def correction (F : E →L[ℂ] V) : E × E →L[ℂ] E × E →L[ℂ] E × E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u : (E × E) =>
        (0 : (E × E) →L[ℂ] E).prod
          ((H.pair (H.normal M F u.2, u.1)).comp
            (F.comp (ContinuousLinearMap.snd ℂ (E) (E))))
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro w
        change ((0 : E), H.pair (H.normal M F (u.2 + v.2), u.1 + v.1) (F w.2)) =
          ((0 : E), H.pair (H.normal M F u.2, u.1) (F w.2)) +
          ((0 : E), H.pair (H.normal M F v.2, v.1) (F w.2))
        rw [map_add, ← Prod.mk_add_mk, map_add, add_apply, Prod.mk_add_mk, add_zero]
      map_smul' := by
        intro c u
        apply ContinuousLinearMap.ext
        intro w
        change ((0 : E), H.pair (H.normal M F (c • u.2), c • u.1) (F w.2)) =
          c • ((0 : E), H.pair (H.normal M F u.2, u.1) (F w.2))
        rw [map_smul]
        change ((0 : E), H.pair (c • (H.normal M F u.2, u.1)) (F w.2)) = _
        rw [map_smul, smul_apply, Prod.smul_mk, smul_zero] }

theorem analytic_equation_on (F : E →L[ℂ] V) (B : Submodule ℂ E)
    (hp : ∀ x ∈ B, H.tangent M (F x) ∈ B)
    (hb : ∀ x ∈ B, ∀ y ∈ B, ∀ v, H.tangent M v ∈ B → H.pair (x,y) v ∈ B) :
    ∃ z : E → E, ContDiffAt ℂ ω z 0 ∧ z 0 = 0 ∧
      (∀ᶠ x in 𝓝 0, x ∈ B → H.normal M F (z x) ∈ B) ∧
      ∀ᶠ x in 𝓝 0, H.pair (M + H.normal M F (z x), M + x) (H.unit + F (z x)) = 0 := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨r,hc,h0,he,hl⟩ := analytic_quadratic_inverse (H.correction M F)
  let f : E → E × E := fun x => (x,x)
  have hf : ContDiffAt ℂ ω f 0 := contDiffAt_id.prodMk contDiffAt_id
  let z := fun x => (r (f x)).2
  have ht : Tendsto f (𝓝 0) (𝓝 0) := hf.continuousAt
  have hn (x : E) (hx : x ∈ B) : H.normal M F x ∈ B := B.sub_mem hx (hp x hx)
  have hsub : ∀ x ∈ B.prod B, ∀ y ∈ B.prod B, H.correction M F x y ∈ B.prod B := by
    intro x hx y hy
    exact ⟨B.zero_mem,hb _ (hn x.2 hx.2) _ hx.1 _ (hp y.2 hy.2)⟩
  have hB := quadratic_preserves (H.correction M F) (B.prod B) hsub r hl
  refine ⟨z, (hc.comp (f := f) 0 hf).snd, congrArg Prod.snd h0, ?_, ?_⟩
  · filter_upwards [ht.eventually hB] with x hx
    intro hx'
    exact hn _ (hx ⟨hx',hx'⟩).2
  filter_upwards [ht.eventually he] with x h
  have h1 : (r (f x)).1 + 0 = x := congrArg Prod.fst h
  rw [add_zero] at h1
  have h2 : z x + H.pair (H.normal M F (z x), (r (f x)).1) (F (z x)) = x :=
    congrArg Prod.snd h
  rw [h1] at h2
  rw [map_add, H.difference]
  have h3 : (M + H.normal M F (z x), M + x) = (M, M) + (H.normal M F (z x), x) := rfl
  rw [h3, map_add, add_apply]
  change M + (z x - H.tangent M (F (z x))) - (M + x) +
    (H.tangent M (F (z x)) + H.pair (H.normal M F (z x), x) (F (z x))) = 0
  calc
    _ = z x + H.pair (H.normal M F (z x), x) (F (z x)) - x := by abel
    _ = 0 := sub_eq_zero.mpr h2

theorem analytic_equation (F : E →L[ℂ] V) :
    ∃ z : E → E, ContDiffAt ℂ ω z 0 ∧ z 0 = 0 ∧
      ∀ᶠ x in 𝓝 0, H.pair (M + H.normal M F (z x), M + x) (H.unit + F (z x)) = 0 := by
  obtain ⟨z,hc,hz,_,he⟩ := H.analytic_equation_on M F ⊤ (fun _ _ => Submodule.mem_top)
    (fun _ _ _ _ _ _ => Submodule.mem_top)
  exact ⟨z,hc,hz,he⟩

end OrbitEquations
end BLMMRPrimitive.Flags
end
