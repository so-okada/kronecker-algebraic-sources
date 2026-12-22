import KroneckerBLMMREulerConvex
import KroneckerBLMMREulerAdapted

/-!
# Adapted patches from convex coordinates

The zero section of a convex patch is convex. If it meets the patch,
the remaining part has the homotopy type of a punctured normal space.
If the zero section misses the patch, the remaining part is the whole
patch. An empty patch gives three empty spaces.
-/

set_option autoImplicit false
namespace BLMMRPrimitive.Flags

variable {X A V : Type} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace V]

def ConvexPatch (a : A → X) (v : V → X) (O : Set X) : Prop :=
  ∃ (r n : ℕ) (U : Set ((Fin r → ℂ) × (Fin n → ℂ))),
    IsOpen U ∧ Convex ℝ U ∧ Nonempty (O ≃ₜ U) ∧
    Nonempty ((a ⁻¹' O : Set A) ≃ₜ
      ({p : (Fin r → ℂ) × (Fin n → ℂ) | p ∈ U ∧ p.2 = 0} : Set ((Fin r → ℂ) × (Fin n → ℂ)))) ∧
    Nonempty ((v ⁻¹' O : Set V) ≃ₜ
      ({p : (Fin r → ℂ) × (Fin n → ℂ) | p ∈ U ∧ p.2 ≠ 0} : Set ((Fin r → ℂ) × (Fin n → ℂ))))

private theorem convex_zero_section {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {U : Set (E × F)} (hc : Convex ℝ U) :
    Convex ℝ {p : E × F | p ∈ U ∧ p.2 = 0} := by
  intro p hp q hq a b ha hb hab
  refine ⟨hc hp.1 hq.1 ha hb hab, ?_⟩
  change a • p.2 + b • q.2 = 0
  rw [hp.2, hq.2, smul_zero, smul_zero, add_zero]

theorem ConvexPatch.adapted {a : A → X} {v : V → X} {O : Set X}
    (h : ConvexPatch a v O) : AdaptedPatch a v O := by
  obtain ⟨r,n,U,ho,hc,⟨e⟩,⟨ea⟩,⟨ev⟩⟩ := h
  by_cases hu : U.Nonempty
  · let : ContractibleSpace U := hc.contractibleSpace hu
    have hO : ContractibleSpace O := e.contractibleSpace
    by_cases hm : ∃ x : Fin r → ℂ, (x, (0 : Fin n → ℂ)) ∈ U
    · obtain ⟨x,hx⟩ := hm
      obtain ⟨d⟩ := convex_punctured ho hc hx
      let := (convex_zero_section hc).contractibleSpace ⟨(x,0),hx,rfl⟩
      exact Or.inr (Or.inr ⟨hO, ea.contractibleSpace, n, ⟨ev.toHomotopyEquiv.trans d⟩⟩)
    · have hn (p : (Fin r → ℂ) × (Fin n → ℂ)) (hp : p ∈ U) : p.2 ≠ 0 := by
        intro hz
        exact hm ⟨p.1, by rw [← hz]; exact hp⟩
      have he : {p : (Fin r → ℂ) × (Fin n → ℂ) | p ∈ U ∧ p.2 ≠ 0} = U := by
        ext p
        exact ⟨And.left, fun hp => ⟨hp, hn p hp⟩⟩
      have ha : IsEmpty (a ⁻¹' O : Set A) :=
        ⟨fun z => hn (ea z).val (ea z).property.1 (ea z).property.2⟩
      exact Or.inr (Or.inl ⟨hO, ha, (ev.trans (Homeomorph.setCongr he)).contractibleSpace⟩)
  · exact Or.inl ⟨⟨fun z => hu ⟨(e z).val, (e z).property⟩⟩,
      ⟨fun z => hu ⟨(ea z).val, (ea z).property.1⟩⟩,
      ⟨fun z => hu ⟨(ev z).val, (ev z).property.1⟩⟩⟩

end BLMMRPrimitive.Flags
