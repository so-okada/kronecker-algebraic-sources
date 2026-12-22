import KroneckerBLMMRFlagLines
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Descent along a family of scalar quotients

Scalar translations of an open set cover its saturation. Hence the
projection onto lines is open and its product with the identity on any
parameter space is a quotient map.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Topology KingWalterExperiment

theorem isOpenMap_toLines (n : ℕ) : IsOpenMap (toLines n) := by
  intro U hu
  apply (toLines_quotient n).isCoinducing.isOpen_preimage.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro v hv
  obtain ⟨w, hw, he⟩ := hv
  obtain ⟨r, hr, hwv⟩ := (toLines_eq w v).mp he
  let F : Punctured n → Punctured n := fun z => ⟨r • z.val, by
    intro hz
    apply z.property
    funext i
    have h : r * z.val i = 0 := congrFun hz i
    exact (mul_eq_zero.mp h).resolve_left hr⟩
  have hs : Continuous (fun z : Punctured n => r • z.val) :=
    (continuous_const_smul r).comp continuous_subtypeVal
  have hc : Continuous F := hs.subtype_mk _
  have heq : F v = w := Subtype.ext hwv.symm
  refine ⟨F ⁻¹' U, ?_, hu.preimage hc, ?_⟩
  · intro z hz
    exact ⟨F z, hz, (toLines_eq (F z) z).mpr ⟨r, hr, rfl⟩⟩
  · change F v ∈ U
    rwa [heq]

theorem toLines_prod_quotient (X : Type) [TopologicalSpace X] (n : ℕ) :
    IsQuotientMap (fun p : X × {v : Fin n → ℂ // v ≠ 0} => (p.1, toLines n p.2)) := by
  have h : IsOpenQuotientMap (fun p : X × Punctured n => (p.1, toLines n p.2)) := by
    refine ⟨?_, continuous_fst.prodMk ((toLines_quotient n).continuous.comp continuous_snd), ?_⟩
    · rintro ⟨x, l⟩
      obtain ⟨v, rfl⟩ := (toLines_quotient n).surjective l
      exact ⟨(x, v), rfl⟩
    · exact (Homeomorph.refl X).isOpenMap.prodMap (isOpenMap_toLines n)
  exact h.isQuotientMap

theorem lines_descend {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (g : X × {v : Fin n → ℂ // v ≠ 0} → Y) (hg : Continuous g)
    (he : ∀ x v w, toLines n v = toLines n w → g (x,v) = g (x,w)) :
    ∃ f : X × lines n → Y, Continuous f ∧ ∀ x v, f (x,toLines n v) = g (x,v) := by
  let s := sectionPoint (toLines_quotient n)
  let f : X × lines n → Y := fun p => g (p.1, s p.2)
  have hf (x : X) (v : Punctured n) : f (x, toLines n v) = g (x, v) :=
    he x (s (toLines n v)) v (sectionPoint_eq (toLines_quotient n) _)
  refine ⟨f, (toLines_prod_quotient X n).continuous_iff.mpr ?_, hf⟩
  exact hg.congr fun p => (hf p.1 p.2).symm

end BLMMRPrimitive.Flags
end
