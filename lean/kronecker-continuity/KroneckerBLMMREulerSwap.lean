import KroneckerBLMMREulerAtlas

/-!
# Transporting an atlas and a local product along a homeomorphism of bases

Pull back every patch of the atlas. On each intersection the restricted
homeomorphism identifies the two bases, and the corresponding inverse
images in the total space agree as sets.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

private def pullIntersection (A : GoodAtlas X) (e : X' ≃ₜ X) (s : Finset (Fin A.n)) :
    (⋂ i ∈ s, e ⁻¹' A.patch i : Set X') ≃ₜ (⋂ i ∈ s, A.patch i : Set X) :=
  e.subtype (p := fun x => x ∈ (⋂ i ∈ s, e ⁻¹' A.patch i : Set X'))
    (q := fun x => x ∈ (⋂ i ∈ s, A.patch i : Set X))
    (by intro x; simp only [Set.mem_iInter, Set.mem_preimage])

def GoodAtlas.pullback (A : GoodAtlas X) (e : X' ≃ₜ X) : GoodAtlas X' where
  n := A.n
  patch := fun i => e ⁻¹' A.patch i
  isOpen := fun i => (A.isOpen i).preimage e.continuous
  cover := fun x => A.cover (e x)
  good := by
    intro s hs
    rcases A.good s hs with h0 | hc
    · exact Or.inl ⟨fun x => h0.false (pullIntersection A e s x)⟩
    · let : ContractibleSpace (⋂ i ∈ s, A.patch i : Set X) := hc
      exact Or.inr (pullIntersection A e s).contractibleSpace

theorem LocalProduct.changeBase {Y F : Type} [TopologicalSpace Y] [TopologicalSpace F]
    (e : X' ≃ₜ X) (h : LocalProduct X Y F) : LocalProduct X' Y F := by
  obtain ⟨A,f,hf,hchart⟩ := h
  refine ⟨A.pullback e,e.symm ∘ f,e.symm.continuous.comp hf,?_⟩
  intro s hs
  obtain ⟨c⟩ := hchart s hs
  have he : (e.symm ∘ f) ⁻¹' (⋂ i ∈ s, e ⁻¹' A.patch i) = f ⁻¹' (⋂ i ∈ s, A.patch i) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iInter, Function.comp_apply, e.apply_symm_apply]
  exact ⟨(Homeomorph.setCongr he).trans
    (c.trans ((pullIntersection A e s).symm.prodCongr (Homeomorph.refl F)))⟩

end BLMMRPrimitive.Flags
end
