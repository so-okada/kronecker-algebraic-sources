import KroneckerBLMMRTowerDefect
import KroneckerBLMMRFlagGeneric

/-! # The analytic slice equations for partial flags -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 250000
namespace BLMMRPrimitive.Flags.Tower

variable {m : ℕ} {R : Finset Label} {K : Cut}

private theorem end_ne {z : endSpace R K} (hz : z ≠ 0) :
    ¬ ∀ t, (z.val t).toLinearMap = 0 := by
  intro he
  apply hz
  apply Subtype.ext
  funext t
  apply ContinuousLinearMap.ext
  intro x
  exact LinearMap.congr_fun (he t) x

theorem defect_same (hr : R.Nonempty) (A B : Rep m R) :
    Related K A B ↔ ∃ z : endSpace R K, z ≠ 0 ∧ defect A.val B.val z = 0 := by
  constructor
  · intro h
    obtain ⟨f,hf,hi⟩ := (related_iff_incidence hr K A B).mp h
    refine ⟨⟨f.val,hf⟩,?_,(defect_zero _ _ _).mpr hi⟩
    intro he
    have hz : f.val = 0 := congrArg Subtype.val he
    have hu : ‖f.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using f.property
    rw [hz,norm_zero] at hu
    exact zero_ne_one hu
  · rintro ⟨z,hz,he⟩
    have hi := (defect_zero _ _ _).mp he
    have hb := central_bijective A B (fun t => (z.val t).toLinearMap) (end_ne hz) hi
    let g : Gauge R := fun t => LinearEquiv.ofBijective (z.val t).toLinearMap (hb t)
    exact ⟨g, fun t k hk => reflects_step (g t) k (z.property t k hk), hi⟩

theorem defect_scalar (hr : R.Nonempty) (A : Rep m R) (z : endSpace R K)
    (he : defect A.val A.val z = 0) : ∃ c : ℂ, z = c • identityEnd R K := by
  by_cases hz : z = 0
  · exact ⟨0,by rw [hz,zero_smul]⟩
  have hi := (defect_zero _ _ _).mp he
  have hb := central_bijective A A (fun t => (z.val t).toLinearMap) (end_ne hz) hi
  let g : Gauge R := fun t => LinearEquiv.ofBijective (z.val t).toLinearMap (hb t)
  obtain ⟨c,_,hc⟩ := central_scalar hr A g hi
  refine ⟨c, Subtype.ext ?_⟩
  funext t
  apply ContinuousLinearMap.ext
  exact hc t

theorem central_open (m : ℕ) (hr : R.Nonempty)
    (hc : (size false R).Coprime (size true R)) :
    IsOpen {A : Blocks m R R | CentralStable A} := by
  obtain ⟨w,hw,hg⟩ := generic_exists R
  let G := insert (0 : ℚ) (times R w)
  have hG : G.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  have hy : ∀ c ∈ times R w, c < G.max' hG + 1 := by
    intro c h
    exact (Finset.le_max' G c (Finset.mem_insert_of_mem h)).trans_lt (lt_add_one _)
  rw [← final_locus m hg hy hc]
  exact isOpen_locus m hw (mem_family.mpr ⟨Finset.Subset.refl _,hr⟩) _

private def equationsIn {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (e : V ≃L[ℂ] ↥(endSpace R K)) (m : ℕ) (hr : R.Nonempty)
    (hc : (size false R).Coprime (size true R)) :
    OrbitEquations V (D := {A : Blocks m R R | CentralStable A}) (proj m R K) where
  opened := central_open m hr hc
  projection := isOpenQuotientMap_proj m R K
  pair := defectPair m e
  unit := e.symm (identityEnd R K)
  nonzero := fun h => identityEnd_ne hr K (e.symm.injective (h.trans (map_zero _).symm))
  difference A B := defect_identity A B e
  scalar A z hz := by
    obtain ⟨c,hc'⟩ := defect_scalar hr A (e z) hz
    refine ⟨c,e.injective ?_⟩
    rw [map_smul,e.apply_symm_apply,hc']
  same A B := by
    rw [proj_eq,defect_same hr A B]
    constructor
    · rintro ⟨z,hz,h⟩
      refine ⟨e.symm z,fun h0 => hz (e.symm.injective (h0.trans (map_zero _).symm)),?_⟩
      change defect A.val B.val (e (e.symm z)) = 0
      rwa [e.apply_symm_apply]
    · rintro ⟨z,hz,h⟩
      exact ⟨e z,fun h0 => hz (e.injective (h0.trans (map_zero _).symm)),h⟩
  move A B h := by
    obtain ⟨g,hg,hi⟩ := (proj_eq (K := K) A B).mp h
    refine ⟨changeLinear m g, changeCoordinates_eq g hi, ?_⟩
    intro Z
    refine ⟨central_change g Z, Eq.symm ((proj_eq _ _).mpr ⟨g,hg,?_⟩)⟩
    intro j x
    change g false (arrowMap Z.val j x) = arrowMap (changeCoordinates g Z.val) j (g true x)
    rw [arrowMap_changeCoordinates, LinearEquiv.symm_apply_apply]

def partialEquations (m : ℕ) (K : Cut) (hr : R.Nonempty)
    (hc : (size false R).Coprime (size true R)) :
    OrbitEquations (endSpace R K) (D := {A : Blocks m R R | CentralStable A}) (proj m R K) :=
  equationsIn (ContinuousLinearEquiv.refl ℂ ↥(endSpace R K)) m hr hc

end BLMMRPrimitive.Flags.Tower
end
