import KroneckerBLMMREulerSplitCover
import KroneckerBLMMREulerPunctured
import KroneckerBLMMREulerAtlas

/-!
# Euler additivity from a cover adapted to two pieces

On an intersection meeting the closed piece, the part in the
complement has the homotopy type of a punctured complex vector space.
Its Euler characteristic vanishes, including in complex dimension zero.
On an intersection missing the closed piece the complement contributes
the entire Euler characteristic.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KingWalterExperiment
open scoped ContinuousMap

variable {X A V : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace V]

def AdaptedPatch (a : A → X) (v : V → X) (O : Set X) : Prop :=
  (IsEmpty O ∧ IsEmpty (a ⁻¹' O : Set A) ∧ IsEmpty (v ⁻¹' O : Set V)) ∨
  (ContractibleSpace O ∧ IsEmpty (a ⁻¹' O : Set A) ∧ ContractibleSpace (v ⁻¹' O : Set V)) ∨
  (ContractibleSpace O ∧ ContractibleSpace (a ⁻¹' O : Set A) ∧
    ∃ n : ℕ, Nonempty ((v ⁻¹' O : Set V) ≃ₕ ({x : Fin n → ℂ | x ≠ 0} : Set (Fin n → ℂ))))

def AdaptedCover (X A V : Type) [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace V] : Prop :=
  ∃ (a : A → X) (v : V → X) (D : GoodAtlas X), Continuous a ∧ Continuous v ∧
    ∀ s : Finset (Fin D.n), s.Nonempty → AdaptedPatch a v (⋂ i ∈ s, D.patch i)

theorem AdaptedPatch.euler {a : A → X} {v : V → X} {O : Set X}
    (h : AdaptedPatch a v O) : SplitEuler a v O := by
  rcases h with ⟨ho,ha,hv⟩ | ⟨ho,ha,hv⟩ | ⟨ho,ha,n,⟨e⟩⟩
  · let := ho
    let := ha
    let := hv
    refine ⟨0,0,?_,empty_euler _,empty_euler _⟩
    rw [add_zero]
    exact empty_euler O
  · let := ho
    let := ha
    let := hv
    refine ⟨0,1,?_,empty_euler _,contractible_euler _⟩
    rw [zero_add]
    exact contractible_euler O
  · let := ho
    let := ha
    refine ⟨1,0,?_,contractible_euler _,heuler_homotopy e (punctured_euler n)⟩
    rw [add_zero]
    exact contractible_euler O

theorem AdaptedCover.euler (h : AdaptedCover X A V) :
    ∃ i j : ℤ, HasEuler X (i+j) ∧ HasEuler A i ∧ HasEuler V j := by
  obtain ⟨a,v,D,ha,hv,hp⟩ := h
  exact split_cover a v ha hv D.patch D.isOpen D.cover (fun s hs => (hp s hs).euler)

end BLMMRPrimitive.Flags
