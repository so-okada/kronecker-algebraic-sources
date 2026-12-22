import KroneckerBLMMRTowerOrbit
import KroneckerBLMMRTowerCentral

/-!
# Continuous changes of bases in a family

For each input column, apply the inverse source change to the basis
vector, evaluate the moving arrow and then apply the sink change.
These evaluations suffice to prove continuity in the matrix entries.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

variable {m : ℕ} {R : Finset Label}

def act (g : Gauge R) (A : Rep m R) : Rep m R :=
  ⟨changeCoordinates g A.val, central_change g A⟩

theorem inter_act (g : Gauge R) (A : Rep m R) : Inter g A.val (act g A).val := by
  intro j x
  change g false (arrowMap A.val j x) = arrowMap (changeCoordinates g A.val) j (g true x)
  rw [arrowMap_changeCoordinates, LinearEquiv.symm_apply_apply]

theorem continuous_act {X : Type} [TopologicalSpace X] (g : X → Gauge R) (A : X → Rep m R)
    (hg : ∀ t, Continuous (fun p : X × Fibre R t => g p.1 t p.2))
    (hi : ∀ t, Continuous (fun p : X × Fibre R t => inv (g p.1) t p.2))
    (ha : Continuous A) : Continuous (fun p => act (g p) (A p)) := by
  have hc : Continuous (fun p => changeCoordinates (g p) (A p).val) := by
    apply continuous_pi
    intro j
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    let e : Fibre R true := fun l => if l = i then 1 else 0
    let x : X → Fibre R true := fun p => inv (g p) true e
    have hx : Continuous x :=
      (hi true).comp (continuous_id.prodMk (show Continuous (fun _ : X => e) from continuous_const))
    have hy : Continuous (fun p => arrowMap (A p).val j (x p)) := by
      apply continuous_pi
      intro v
      simp only [arrowMap_apply]
      apply continuous_finsetSum
      intro l _
      have h : Continuous (fun p => (A p).val j l v) :=
        (continuous_apply v).comp ((continuous_apply l).comp
          ((continuous_apply j).comp (continuous_subtypeVal.comp ha)))
      exact h.mul ((continuous_apply l).comp hx)
    have hz : Continuous (fun p => g p false (arrowMap (A p).val j (x p))) :=
      (hg false).comp (continuous_id.prodMk hy)
    have he (p : X) : changeCoordinates (g p) (A p).val j i k =
        g p false (arrowMap (A p).val j (x p)) k := by
      change _ = g p false (arrowMap (A p).val j ((g p true).symm e)) k
      rw [← arrowMap_changeCoordinates]
      simp [arrowMap_apply, e, mul_ite]
    simp only [he]
    exact (continuous_apply k).comp hz
  exact hc.subtype_mk (fun p => central_change (g p) (A p))

end BLMMRPrimitive.Flags.Tower
end
