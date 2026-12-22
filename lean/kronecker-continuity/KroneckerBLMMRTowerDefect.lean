import KroneckerBLMMRTowerOpen
import KroneckerBLMMRSmoothFlag

/-!
# Linear equations at a partial flag cut

At a cut K the changes are pairs of endomorphisms preserving the
coordinate steps below K. The commutation defect uses the sign
target times first arrow minus second arrow times source.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
namespace BLMMRPrimitive.Flags.Tower

def endSpace (R : Finset Label) (K : Cut) : Submodule ℂ (EndPair R) where
  carrier := {f | ∀ t k, k < K t → ∀ x, x ∈ stepSpace R t k → f t x ∈ stepSpace R t k}
  zero_mem' := fun t k _ _ _ => (stepSpace R t k).zero_mem
  add_mem' := fun {_ _} ha hb t k hk x hx =>
    (stepSpace R t k).add_mem (ha t k hk x hx) (hb t k hk x hx)
  smul_mem' := fun c _ ha t k hk x hx => (stepSpace R t k).smul_mem c (ha t k hk x hx)

def identityEnd (R : Finset Label) (K : Cut) : endSpace R K :=
  ⟨fun _ => ContinuousLinearMap.id ℂ _,fun _ _ _ _ hx => hx⟩

variable {m : ℕ} {R : Finset Label} {K : Cut}

theorem identityEnd_ne (hr : R.Nonempty) (K : Cut) : identityEnd R K ≠ 0 := by
  intro he
  obtain ⟨i,hi⟩ := hr
  let p : ↥(part i.1 R) := ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  let x : Fibre R i.1 := fun _ => 1
  exact one_ne_zero (congrArg (fun g : endSpace R K => g.val i.1 x p) he : (1 : ℂ) = 0)

def defect (A B : Blocks m R R) (z : endSpace R K) : Blocks m R R :=
  fun j i k => LinearMap.toMatrix'
    (((z.val false).toLinearMap.comp (arrowMap A j)) -
      (arrowMap B j).comp (z.val true).toLinearMap) k i

theorem defect_apply (A B : Blocks m R R) (z : endSpace R K) (j : Fin m) (x : Fibre R true) :
    arrowMap (defect A B z) j x =
      z.val false (arrowMap A j x) - arrowMap B j (z.val true x) := by
  let f := ((z.val false).toLinearMap.comp (arrowMap A j)) -
    (arrowMap B j).comp (z.val true).toLinearMap
  change Matrix.toLin' (LinearMap.toMatrix' f) x = f x
  simp only [Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']

theorem arrow_ext {A B : Blocks m R R} (h : ∀ j x, arrowMap A j x = arrowMap B j x) :
    A = B := offMap_ext h

theorem defect_zero (A B : Blocks m R R) (z : endSpace R K) :
    defect A B z = 0 ↔ ∀ j x, z.val false (arrowMap A j x) = arrowMap B j (z.val true x) := by
  have h0 (j : Fin m) (x : Fibre R true) : arrowMap (0 : Blocks m R R) j x = 0 := by
    funext k
    simp [arrowMap_apply]
  constructor
  · intro h j x
    apply sub_eq_zero.mp
    rw [← defect_apply,h,h0]
  · intro h
    apply arrow_ext
    intro j x
    rw [defect_apply,h,sub_self,h0]

def defectMap (A B : Blocks m R R) (K : Cut) : endSpace R K →L[ℂ] Blocks m R R :=
  LinearMap.toContinuousLinearMap
    { toFun := defect A B
      map_add' := by
        intro u v
        apply arrow_ext
        intro j x
        rw [defect_apply,arrow_add,defect_apply,defect_apply]
        change u.val false _ + v.val false _ - arrowMap B j (u.val true x + v.val true x) = _
        rw [map_add]
        abel
      map_smul' := by
        intro c u
        apply arrow_ext
        intro j x
        change arrowMap (defect A B (c • u)) j x = arrowMap (c • defect A B u) j x
        rw [defect_apply,arrow_smul,defect_apply]
        change c • u.val false _ - arrowMap B j (c • u.val true x) = _
        rw [map_smul,smul_sub] }

-- Keep the domain abstract while constructing the iterated operator.
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def defectPair (m : ℕ) (e : V ≃L[ℂ] ↥(endSpace R K)) :
    (Blocks m R R × Blocks m R R) →L[ℂ] V →L[ℂ] Blocks m R R :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p : Blocks m R R × Blocks m R R => (defectMap p.1 p.2 K).comp e.toContinuousLinearMap
      map_add' := by
        intro p q
        apply ContinuousLinearMap.ext
        intro z
        apply arrow_ext
        intro j x
        change arrowMap (defect (p.1 + q.1) (p.2 + q.2) (e z)) j x =
          arrowMap (defect p.1 p.2 (e z) + defect q.1 q.2 (e z)) j x
        rw [defect_apply,arrow_add,arrow_add,map_add,arrow_add,defect_apply,defect_apply]
        abel
      map_smul' := by
        intro c p
        apply ContinuousLinearMap.ext
        intro z
        apply arrow_ext
        intro j x
        change arrowMap (defect (c • p.1) (c • p.2) (e z)) j x =
          arrowMap (c • defect p.1 p.2 (e z)) j x
        rw [defect_apply,arrow_smul,arrow_smul,map_smul,arrow_smul,defect_apply,smul_sub] }

theorem defect_identity (A B : Blocks m R R) (e : V ≃L[ℂ] ↥(endSpace R K)) :
    defectPair m e (A,B) (e.symm (identityEnd R K)) = A - B := by
  change defect A B (e (e.symm (identityEnd R K))) = A - B
  rw [e.apply_symm_apply]
  apply arrow_ext
  intro j x
  rw [defect_apply]
  change offMap A j x - offMap B j x = offMap (A - B) j x
  simpa only [one_smul] using (offMap_sub_smul A B 1 j x).symm

end BLMMRPrimitive.Flags.Tower
end
