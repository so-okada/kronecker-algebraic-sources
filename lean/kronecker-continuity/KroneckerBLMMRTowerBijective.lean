import KroneckerBLMMRTowerModel

/-!
# Invertibility at the central stable locus

The kernel and image of an intertwiner are invariant pairs. Their
central weights add to zero by rank-nullity on each arm. For a nonzero
intertwiner stability therefore forces the kernel to vanish. Once an
arm map is invertible, preservation of a flag step implies reflection.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower
open Module

theorem central_bijective {m : ℕ} {R : Finset Label} (A B : Rep m R)
    (f : ∀ t, Fibre R t →ₗ[ℂ] Fibre R t) (hne : ¬ ∀ t, f t = 0)
    (h : ∀ j x, f false (arrowMap A.val j x) = arrowMap B.val j (f true x)) :
    ∀ t, Function.Bijective (f t) := by
  let K : Spaces R := fun t => LinearMap.ker (f t)
  let I : Spaces R := fun t => LinearMap.range (f t)
  have hK : Invariant A.val K := by
    intro j x hx
    change f true x = 0 at hx
    change f false (arrowMap A.val j x) = 0
    rw [h, hx, map_zero]
  have hI : Invariant B.val I := by
    intro j y hy
    obtain ⟨x,hx⟩ := hy
    refine ⟨arrowMap A.val j x, ?_⟩
    rw [h, hx]
  have hk : K ≠ ⊤ := fun he =>
    hne (fun t => LinearMap.ker_eq_top.mp (congrFun he t))
  have hi : I ≠ ⊥ := fun he =>
    hne (fun t => LinearMap.range_eq_bot.mp (congrFun he t))
  have hs (t : Bool) : finrank ℂ (I t) + finrank ℂ (K t) = size t R := by
    refine (f t).finrank_range_add_finrank_ker.trans ?_
    simp [Fibre, size]
  have hw : slopeNumerator (size false R) (size true R) I +
      slopeNumerator (size false R) (size true R) K = 0 := by
    calc
      _ = (size false R : ℤ) * ((finrank ℂ (I true) : ℤ) + finrank ℂ (K true)) -
          (size true R : ℤ) * ((finrank ℂ (I false) : ℤ) + finrank ℂ (K false)) := by
        unfold slopeNumerator
        ring
      _ = 0 := by rw [← Nat.cast_add, ← Nat.cast_add, hs, hs, mul_comm, sub_self]
  have hle : slopeNumerator (size false R) (size true R) I ≤ 0 := by
    by_cases he : I = ⊤
    · rw [he]
      simp [slopeNumerator, Fibre, size, mul_comm]
    · exact (B.property I hI hi he).le
  have hbot : K = ⊥ := by
    by_contra hn
    have hlt := A.property K hK hn hk
    omega
  intro t
  have hinj : Function.Injective (f t) := LinearMap.ker_eq_bot.mp (congrFun hbot t)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

theorem reflects_step {R : Finset Label} {t : Bool}
    (g : Fibre R t ≃ₗ[ℂ] Fibre R t) (k : ℕ)
    (h : ∀ x, x ∈ stepSpace R t k → g x ∈ stepSpace R t k) (x : Fibre R t) :
    g x ∈ stepSpace R t k ↔ x ∈ stepSpace R t k := by
  let P := stepSpace R t k
  have hle : P.map g.toLinearMap ≤ P := by
    rintro _ ⟨y,hy,rfl⟩
    exact h y hy
  have he := Submodule.eq_of_le_of_finrank_le hle (g.finrank_map_eq P).ge
  refine ⟨?_, h x⟩
  intro hx
  have hm : g x ∈ P.map g.toLinearMap := by rw [he]; exact hx
  obtain ⟨y,hy,heq⟩ := hm
  have hyx : y = x := g.injective heq
  rwa [← hyx]

end BLMMRPrimitive.Flags.Tower
