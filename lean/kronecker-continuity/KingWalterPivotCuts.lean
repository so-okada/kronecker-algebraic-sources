import KingWalterPivotWeight
import KingWalterPunctured

/-! Assign all complex entries outside the identity block independently. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace KingWalterExperiment
open Module KroneckerFiniteQuiverHom KroneckerAllMPublishedDatum KroneckerScopedModuli
open scoped Matrix
variable {m b : ℕ}

def fillSlice (I : Pivot m b) (v : Columns m b) : Columns m b :=
  fun j => if h : j ∈ I.val then Pi.single ((pivotEquiv I).symm ⟨j,h⟩) 1 else v j

theorem fillSlice_mem (I : Pivot m b) (v : Columns m b) : fillSlice I v ∈ pivotSlice I := by
  apply (pivotSlice_iff I _).mpr
  intro k
  rw [fillSlice,dite_eq_left (pivot_mem I k)]
  change (Pi.single ((pivotEquiv I).symm (pivotEquiv I k)) 1 : Fin b → ℂ) = _
  rw [Equiv.symm_apply_apply]

theorem pivotSlice_convex (I : Pivot m b) : Convex ℝ (pivotSlice I) := by
  intro z hz w hw a c _ _ hac
  apply (pivotSlice_iff I _).mpr
  intro k
  change a • z (pivot I k) + c • w (pivot I k) = _
  rw [(pivotSlice_iff I z).mp hz, (pivotSlice_iff I w).mp hw, ← add_smul, hac, one_smul]

theorem pivotSlice_euler (I : Pivot m b) : HasEuler (pivotSlice I) 1 :=
  convex_euler (pivotSlice_convex I) ⟨_, fillSlice_mem I 0⟩

def entryCoordinate (p : (Fin m × Fin b) × Bool) (z : Columns m b) : ℝ :=
  realCoordinate (p.1.2,p.2) (z p.1.1)

theorem entry_linear (p : (Fin m × Fin b) × Bool) : IsLinearMap ℝ (entryCoordinate p) := by
  rcases p with ⟨⟨j,k⟩, _ | _⟩ <;> constructor <;> intros <;> simp [entryCoordinate,realCoordinate]

theorem entry_continuous (p : (Fin m × Fin b) × Bool) : Continuous (entryCoordinate p) :=
  (realCoordinate_continuous (p.1.2,p.2)).comp (continuous_apply p.1.1)

theorem pivotOverlap_euler (I : Pivot m b) :
    HasEuler (pivotSlice I ∩ earlier I : Set (Columns m b)) 0 := by
  let T := freePairs I ×ˢ (Finset.univ : Finset Bool)
  have hf : freeCoordinates entryCoordinate T (pivotSlice I) := by
    intro a
    let v : Columns m b := fun j k => ⟨a ((j,k),true),a ((j,k),false)⟩
    refine ⟨_, fillSlice_mem I v, ?_⟩
    rintro ⟨⟨j,k⟩,t⟩ hj
    have hn : j ∉ I.val := (Finset.mem_filter.mp (Finset.mem_product.mp hj).1).2.1
    cases t <;> simp [entryCoordinate,realCoordinate,fillSlice,hn,v]
  have he : cuts entryCoordinate T = earlier I := by
    ext z
    constructor
    · rintro ⟨⟨p,t⟩,hp,hz⟩
      refine ⟨p,(Finset.mem_product.mp hp).1, fun h => hz ?_⟩
      simp [entryCoordinate,realCoordinate,h]
    · rintro ⟨p,hp,hz⟩
      by_cases hr : (z p.1 p.2).re = 0
      · refine ⟨(p,false),Finset.mem_product.mpr ⟨hp,Finset.mem_univ _⟩,?_⟩
        exact fun h => hz (Complex.ext hr h)
      · exact ⟨(p,true),Finset.mem_product.mpr ⟨hp,Finset.mem_univ _⟩,hr⟩
  have hc : T.card = (freePairs I).card * 2 := by simp [T]
  have h := cut_euler entryCoordinate entry_continuous entry_linear T
    (pivotSlice I) (pivotSlice_convex I) hf
  rw [he, hc, mul_comm, pow_mul, neg_one_sq, one_pow, sub_self] at h
  exact h

end KingWalterExperiment
