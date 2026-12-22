import KroneckerBLMMRFlagAssembly
import KroneckerBLMMRFlagLocalFrames
import KroneckerBLMMRFlagPaired

/-!
# Tangency to the condition of preserving a fixed pair

If the infinitesimal orbit motion at a triangular tuple preserves U,
then the component of the infinitesimal change from U to the quotient
intertwines the two stable factors. Injectivity of the reverse
coboundary kills that component.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace BLMMRPrimitive.Flags
open Module

variable {m : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}
    {U : Spaces R} {A : Blocks m R R} {B : Blocks m S S} {C : Blocks m T T}
    {u : Blocks m S T} {d : Adapted R S T U}

def incidenceSpace (d : Adapted R S T U) (m : ℕ) : Submodule ℂ (Blocks m R R) :=
  LinearMap.range (d.assembleLinear m)

theorem mem_incidence (d : Adapted R S T U) (A : Blocks m R R) :
    A ∈ incidenceSpace d m ↔ Invariant A U := by
  change A ∈ Set.range (fun p : Blocks m S S × Blocks m T T × Blocks m S T =>
    d.assemble p.1 p.2.1 p.2.2) ↔ _
  rw [d.range_assemble m]
  rfl

private theorem invariant_pair_iff (X Y : Blocks m R R) (f : Changes R R) :
    Invariant (paired m R (X,Y) f) U ↔ ∀ j x, x ∈ U true →
      arrowMap Y j (filterMap f true x) - filterMap f false (arrowMap X j x) ∈ U false := by
  have he (j : Fin m) (x : Fibre R true) :
      arrowMap (paired m R (X,Y) f) j x =
        -(arrowMap Y j (filterMap f true x) - filterMap f false (arrowMap X j x)) := by
    rw [paired_apply, ← offMap_coboundary X Y f j x]
    funext i
    simp only [arrowMap_apply,offMap_apply,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  unfold Invariant
  simp only [he,Submodule.neg_mem_iff]

theorem Adapted.Triangular.tangent_preserves (h : d.Triangular A B C u)
    (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T)
    (hb : SlopeStable w c B) (hc : SlopeStable w c C)
    (f : Changes R R) (hf : Invariant (paired m R (A,A) f) U) :
    ∀ t x, x ∈ U t → filterMap f t x ∈ U t := by
  let i (t : Bool) : Fibre T t →ₗ[ℂ] Fibre R t :=
    (d.e t).symm.toLinearMap.comp (LinearMap.inr ℂ (Fibre S t) (Fibre T t))
  let p (t : Bool) : Fibre R t →ₗ[ℂ] Fibre S t :=
    (LinearMap.fst ℂ (Fibre S t) (Fibre T t)).comp (d.e t).toLinearMap
  have hi (t : Bool) (x : Fibre T t) : d.e t (i t x) = (0,x) :=
    (d.e t).apply_symm_apply _
  have hu (t : Bool) (x : Fibre T t) : i t x ∈ U t := by
    rw [d.sub,hi]
  have hin (j : Fin m) (x : Fibre T true) :
      arrowMap A j (i true x) = i false (arrowMap C j x) := by
    apply (d.e false).injective
    rw [h,hi,hi]
    simp only [map_zero,zero_add]
  have hout (j : Fin m) (x : Fibre R true) :
      p false (arrowMap A j x) = arrowMap B j (p true x) := congrArg Prod.fst (h j x)
  let g := fun t => (p t).comp ((filterMap f t).comp (i t))
  have hstep (t : Bool) (k : ℕ) (x : Fibre T t) (hx : x ∈ stepSpace T t k) :
      g t x ∈ stepSpace S t k := by
    have hm : i t x ∈ stepSpace R t k := by
      rw [d.step,hi]
      exact ⟨(stepSpace S t k).zero_mem,hx⟩
    exact ((d.step t k _).mp (filterMap_step f t k _ hm)).1
  obtain ⟨z,hz⟩ := exists_change g hstep
  have he : coboundary C B z = 0 := by
    apply offMap_ext
    intro j x
    have hm := (invariant_pair_iff _ _ _).mp hf j _ (hu true x)
    have h0 : p false (arrowMap A j (filterMap f true (i true x)) -
        filterMap f false (arrowMap A j (i true x))) = 0 := (d.sub false _).mp hm
    rw [map_sub,hout,hin] at h0
    rw [offMap_coboundary,hz,hz]
    refine h0.trans ?_
    funext k
    simp [offMap_apply]
  have hzero : z = 0 :=
    tied_coboundary_injective hw hg ht.flip ⟨C,hc⟩ ⟨B,hb⟩ (he.trans (map_zero _).symm)
  intro t x hx
  let y := (d.e t x).2
  have hy : i t y = x := by
    apply (d.e t).injective
    rw [hi]
    exact Prod.ext ((d.sub t x).mp hx).symm rfl
  rw [← hy]
  apply (d.sub t _).mpr
  change g t y = 0
  rw [← hz,hzero]
  funext k
  simp [filterMap_apply,changeEntry]

theorem Adapted.Triangular.incidence_condition (h : d.Triangular A B C u)
    (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T)
    (hb : SlopeStable w c B) (hc : SlopeStable w c C) :
    ∀ X ∈ incidenceSpace d m, ∀ Y ∈ incidenceSpace d m, ∀ f,
      paired m R (A,A) f ∈ incidenceSpace d m → paired m R (X,Y) f ∈ incidenceSpace d m := by
  intro X hx Y hy f hf
  have hs := h.tangent_preserves hw hg ht hb hc f ((mem_incidence d _).mp hf)
  apply (mem_incidence d _).mpr
  apply (invariant_pair_iff _ _ _).mpr
  intro j x hm
  exact (U false).sub_mem ((mem_incidence d Y).mp hy j _ (hs true x hm))
    (hs false _ ((mem_incidence d X).mp hx j x hm))

end BLMMRPrimitive.Flags
end
