import KroneckerBLMMRFlagRealize
import KroneckerBLMMRFlagLineLift
import KroneckerBLMMRFlagLineCompact
import KroneckerBLMMRFlagWallHausdorff
import KroneckerBLMMREulerCompactPatch

/-!
# Geometric fibres of the wall projection

A compact subset with continuous representatives and a fixed choice
of extension coordinates has the expected product as its inverse image.
For a singleton such choices always exist.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags
open Module

variable {m n : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}
    (hw : Decreasing L w) (hg : Generic L w) (ht : Tied L w c S T) (he : S ∪ T = R)
    {K : Set (orbit (locus m w c S) × orbit (locus m w c T))}

theorem BlockFamily.parametrize (P : BlockFamily m w c S T n K)
    (hp : ∀ x, P.base x = x.val) :
    ∃ g : K × lines n → orbit (nonsplit m w c R T), Continuous g ∧ Function.Injective g ∧
      (∀ z, factorMap hw hg ht he (g z) = z.1.val) ∧
      (∀ y, factorMap hw hg ht he y ∈ K → ∃ z, g z = y) := by
  have hi : Function.Injective P.base :=
    fun x y h => Subtype.ext ((hp x).symm.trans (h.trans (hp y)))
  obtain ⟨g,hg',hj,heq,hs⟩ := P.realize hw hg ht he hi
  refine ⟨g,hg',hj,fun z => (heq z).trans (hp z.1),?_⟩
  intro y hy
  let x : K := ⟨factorMap hw hg ht he y,hy⟩
  obtain ⟨l,hl⟩ := hs x y (hp x).symm
  exact ⟨(x,l),hl⟩

theorem BlockFamily.compact_patch (P : BlockFamily m w c S T n K)
    (hp : ∀ x, P.base x = x.val) (hk : IsCompact K) :
    ∃ e : (factorMap hw hg ht he ⁻¹' K : Set (orbit (nonsplit m w c R T))) ≃ₜ (K × lines n),
      ∀ y, (e y).1.val = factorMap hw hg ht he y.val := by
  let := lines_compact n
  let := nonsplit_t2 m hw hg ht he
  obtain ⟨g,hg',hi,hp',hs⟩ := P.parametrize hw hg ht he hp
  exact compact_patch_homeomorph (factorMap hw hg ht he) hk g hg' hi hp' hs

private def dropSingleton {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x : X) :
    (({x} : Set X) × Y) ≃ₜ Y where
  toFun := Prod.snd
  invFun y := (⟨x,rfl⟩,y)
  left_inv z := Prod.ext (Subtype.ext (Set.mem_singleton_iff.mp z.1.property).symm) rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd
  continuous_invFun := continuous_const.prodMk continuous_id

/-- The entire fibre, with the subspace topology of the nonsplit quotient.
The argument also covers a zero-dimensional extension space. -/
theorem factorMap_fibre_homeomorph (B : locus m w c S) (C : locus m w c T) :
    Nonempty ((factorMap hw hg ht he ⁻¹'
      {(Quotient.mk (orbitRel (locus m w c S)) B,Quotient.mk (orbitRel (locus m w c T)) C)} :
      Set (orbit (nonsplit m w c R T))) ≃ₜ lines (finrank ℂ (ExtensionSpace B.val C.val))) := by
  let z : orbit (locus m w c S) × orbit (locus m w c T) :=
    (Quotient.mk (orbitRel (locus m w c S)) B,Quotient.mk (orbitRel (locus m w c T)) C)
  let K : Set (orbit (locus m w c S) × orbit (locus m w c T)) := {z}
  obtain ⟨f,hf⟩ := line_lift B.val C.val
  let P : BlockFamily m w c S T (finrank ℂ (ExtensionSpace B.val C.val)) K :=
    ⟨fun _ => B,fun _ => C,continuous_const,continuous_const,f,fun _ => hf⟩
  have hp (x : K) : P.base x = x.val := (Set.mem_singleton_iff.mp x.property).symm
  obtain ⟨e,_⟩ := P.compact_patch hw hg ht he hp isCompact_singleton
  exact ⟨e.trans (dropSingleton z)⟩

end BLMMRPrimitive.Flags
end
