import KroneckerBLMMREulerCover
import KroneckerBLMMREulerProduct
import KingWalterGrassmannEuler

/-!
# Euler multiplication from a finite trivializing cover

For each nonempty intersection of the cover we require a homeomorphism
from its inverse image to a product. No coherence information is needed
for the Euler calculation. A separate argument treats empty intersections.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KingWalterExperiment KroneckerScopedModuli KroneckerAllMPublishedDatum
open KroneckerOrdinarySingularEuler

structure GoodAtlas (X : Type) [TopologicalSpace X] where
  n : ℕ
  patch : Fin n → Set X
  isOpen : ∀ i, IsOpen (patch i)
  cover : ∀ x, ∃ i, x ∈ patch i
  good : ∀ s : Finset (Fin n), s.Nonempty →
    IsEmpty (⋂ i ∈ s, patch i : Set X) ∨ ContractibleSpace (⋂ i ∈ s, patch i : Set X)

def LocalProduct (X Y F : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace F] : Prop :=
  ∃ (A : GoodAtlas X) (f : Y → X), Continuous f ∧
    ∀ s : Finset (Fin A.n), s.Nonempty →
      Nonempty ((f ⁻¹' (⋂ i ∈ s, A.patch i) : Set Y) ≃ₜ
        ((⋂ i ∈ s, A.patch i : Set X) × F))

variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]
    {k e : ℤ}

theorem heuler_unique (h : HasEuler X e) (h' : HasEuler X k) : e = k := by
  obtain ⟨_,rfl⟩ := h
  exact h'.choose_spec

theorem GoodAtlas.finite_euler (A : GoodAtlas X) : ∃ k : ℤ, HasEuler X k := by
  suffices ∃ e : ℤ, HasEuler X e ∧ HasEuler X (1 * e) by
    obtain ⟨v,h,_⟩ := this
    exact ⟨v,h⟩
  refine cover_multiplier id continuous_id A.patch A.isOpen A.cover 1 ?_
  intro s hs
  rcases A.good s hs with h | h
  · let _ := h
    exact ⟨0, empty_euler _, by rw [one_mul]; exact empty_euler (⋂ i ∈ s, A.patch i : Set X)⟩
  · let _ := h
    exact ⟨1, contractible_euler _, by rw [one_mul]; exact contractible_euler (⋂ i ∈ s, A.patch i : Set X)⟩

theorem LocalProduct.euler (p : LocalProduct X Y F) (hx : HasEuler X e)
    (hf : HasEuler F k) : HasEuler Y (k * e) := by
  obtain ⟨A,f,hc,ht⟩ := p
  suffices ∃ v : ℤ, HasEuler X v ∧ HasEuler Y (k * v) by
    obtain ⟨v,hv,hy⟩ := this
    rw [heuler_unique hx hv]
    exact hy
  refine cover_multiplier f hc A.patch A.isOpen A.cover k ?_
  intro s hs
  obtain ⟨t⟩ := ht s hs
  rcases A.good s hs with h | h
  · let _ := h
    exact ⟨0,empty_euler _,by rw [mul_zero]; exact transfer_euler t (empty_euler _)⟩
  · let _ := h
    exact ⟨1,contractible_euler _,by
      rw [mul_one]
      exact transfer_euler t (heuler_prod_contractible _ hf)⟩

theorem GoodAtlas.prod_euler (A : GoodAtlas X) (hx : HasEuler X e) (hf : HasEuler F k) :
    HasEuler (X × F) (e*k) := by
  have p : LocalProduct X (X × F) F := by
    refine ⟨A,Prod.fst,continuous_fst,?_⟩
    intro s _
    exact ⟨{
      toFun := fun x => (⟨x.val.1,x.property⟩,x.val.2)
      invFun := fun x => ⟨(x.1.val,x.2),x.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtypeVal.fst.subtype_mk _).prodMk
        continuous_subtypeVal.snd
      continuous_invFun := ((continuous_fst.subtypeVal).prodMk continuous_snd).subtype_mk _
    }⟩
  rw [mul_comm]
  exact p.euler hx hf

/-- One-dimensional source and sink give the projective space of lines
in the arrow space, including the empty projective space in rank zero. -/
def lines (n : ℕ) : TopCat.{0} := KroneckerPublishedModuli.canonical (datum n 1 1)

theorem lines_euler (G : Geometry) (n : ℕ) : HasEuler (lines n) (n : ℤ) := by
  have h := grassmann_euler G n 1
  rw [Nat.choose_one_right] at h
  exact transfer_euler (G.comparison _) h

end BLMMRPrimitive.Flags
end
