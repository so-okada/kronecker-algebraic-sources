import KingWalterPunctured

/-! The complement of the origin in complex affine space has Euler
characteristic zero. Each complex coordinate supplies two real cuts. -/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KingWalterExperiment

theorem punctured_euler (n : ℕ) :
    HasEuler ({x : Fin n → ℂ | x ≠ 0} : Set (Fin n → ℂ)) 0 := by
  let T := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset Bool)
  have hf : freeCoordinates realCoordinate T Set.univ := by
    intro a
    refine ⟨fun j => ⟨a (j, true), a (j, false)⟩, Set.mem_univ _, ?_⟩
    rintro ⟨j, b⟩ _
    cases b <;> rfl
  have he : cuts realCoordinate T = {x : Fin n → ℂ | x ≠ 0} := by
    ext z
    constructor
    · rintro ⟨⟨j, b⟩, _, hj⟩ hz
      apply hj
      simp [realCoordinate, hz]
    · intro hz
      have hn : ∃ j, z j ≠ 0 := by
        by_contra! h
        exact hz (funext h)
      obtain ⟨j, hj⟩ := hn
      by_cases hr : (z j).re = 0
      · refine ⟨(j, false), by simp [T], ?_⟩
        exact fun h => hj (Complex.ext hr h)
      · exact ⟨(j, true), by simp [T], hr⟩
  have hc : T.card = n * 2 := by simp [T]
  have h := cut_euler realCoordinate realCoordinate_continuous realCoordinate_linear
    T Set.univ convex_univ hf
  rw [Set.univ_inter, he, hc, mul_comm n 2, pow_mul, neg_one_sq, one_pow, sub_self] at h
  exact h

end BLMMRPrimitive.Flags
