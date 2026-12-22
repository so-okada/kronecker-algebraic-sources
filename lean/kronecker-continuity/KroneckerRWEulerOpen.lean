import KroneckerCitedGeometry
import KingWalterMayerVietoris

/-! Reuse the King–Walter proof’s ordinary Euler predicate and
Mayer–Vietoris computation on open pairs. -/
noncomputable section
set_option autoImplicit false
namespace TorusLocalization
open KingDimcaExperiment KroneckerOrdinarySingularEuler

abbrev HasEuler (X : Type) [TopologicalSpace X] (z : ℤ) : Prop :=
  KingWalterExperiment.HasEuler X z

theorem HasEuler.homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {a : ℤ} (h : HasEuler Y a) : HasEuler X a := by
  obtain ⟨hy,rfl⟩ := h
  have he := admissible_of_homotopyEquiv (X := TopCat.of X) (Y := TopCat.of Y) e hy
  refine ⟨he,?_⟩
  unfold ordinaryEuler
  congr 1
  funext n
  rw [betti_homotopyEquiv (X := TopCat.of X) (Y := TopCat.of Y) e]

namespace HasEuler
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {a b c : ℤ}

theorem unique (h : HasEuler X a) (k : HasEuler X b) : a = b := by
  obtain ⟨_,rfl⟩ := h
  obtain ⟨_,rfl⟩ := k
  rfl

theorem transfer (e : X ≃ₜ Y) (h : HasEuler Y a) : HasEuler X a :=
  KingWalterExperiment.transfer_euler e h

theorem empty [IsEmpty X] : HasEuler X 0 := KingWalterExperiment.empty_euler X

theorem signed_support (T : TopCat.{0}) (h : Admissible T) :
    Function.HasFiniteSupport (fun n : ℕ => (-1 : ℤ) ^ n * (betti T n : ℤ)) := by
  apply h.2.subset
  intro n hn
  by_contra h0
  change ¬betti T n ≠ 0 at h0
  exact hn (by simp [not_not.mp h0])

theorem cover (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hc : ∀ x, x ∈ U ∨ x ∈ V)
    (hu : HasEuler U a) (hv : HasEuler V b) (hi : HasEuler (U ∩ V : Set X) c) :
    HasEuler X (a+b-c) := by
  obtain ⟨h₁,rfl⟩ := hu
  obtain ⟨h₂,rfl⟩ := hv
  obtain ⟨h₃,rfl⟩ := hi
  have he := admissible_of_two_open_cover (TopCat.of X) U V hU hV hc h₁ h₂ h₃
  exact ⟨he, eq_sub_iff_add_eq.mpr
    (KingWalterExperiment.euler_two_open (TopCat.of X) U V hU hV hc he h₁ h₂ h₃)⟩

theorem two (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hc : ∀ x, x ∈ U ∨ x ∈ V) (hd : ∀ x, x ∈ U → x ∈ V → False)
    (hu : HasEuler U a) (hv : HasEuler V b) : HasEuler X (a+b) := by
  let : IsEmpty ↥(U ∩ V : Set X) := ⟨fun x => hd x.val x.property.1 x.property.2⟩
  simpa only [sub_zero] using cover U V hU hV hc hu hv empty

end HasEuler
end TorusLocalization
