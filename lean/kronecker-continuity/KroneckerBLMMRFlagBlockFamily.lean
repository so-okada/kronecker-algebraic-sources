import KroneckerBLMMRFlagProjection
import KroneckerBLMMRFlagAssembly
import KroneckerBLMMRFlagLinesProduct

/-!
# A family of extensions over chosen representatives

A single linear map lifts the extension coordinates over the entire
parameter space. This is a condition on the matrices of the two
factors. It does not refer to a bundle on their orbit space.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace BLMMRPrimitive.Flags

structure BlockFamily (m : ℕ) (w : Label → ℚ) (c : ℚ) (S T : Finset Label)
    (n : ℕ) (X : Type) [TopologicalSpace X] where
  left : X → locus m w c S
  right : X → locus m w c T
  contLeft : Continuous left
  contRight : Continuous right
  lift : (Fin n → ℂ) →ₗ[ℂ] Blocks m S T
  bijective : ∀ x, Function.Bijective
    ((extensionClass (left x).val (right x).val).comp lift)

namespace BlockFamily

variable {m n : ℕ} {L R S T : Finset Label} {w : Label → ℚ} {c : ℚ}
    {X : Type} [TopologicalSpace X] (P : BlockFamily m w c S T n X)

def base (x : X) : orbit (locus m w c S) × orbit (locus m w c T) :=
  (Quotient.mk (orbitRel (locus m w c S)) (P.left x),
    Quotient.mk (orbitRel (locus m w c T)) (P.right x))

theorem nz (x : X) (v : {v : Fin n → ℂ // v ≠ 0}) :
    extensionClass (P.left x).val (P.right x).val (P.lift v.val) ≠ 0 := by
  intro hz
  apply v.property
  apply (P.bijective x).1
  rw [map_zero]
  exact hz

variable {U : Spaces R} (d : Adapted R S T U) (hj : jumps U = T)
    (ht : Tied L w c S T) (he : S ∪ T = R)

def matrix (p : X × {v : Fin n → ℂ // v ≠ 0}) : nonsplit m w c R T :=
  ⟨d.assemble (P.left p.1).val (P.right p.1).val (P.lift p.2.val),
    (d.present hj (P.left p.1).property (P.right p.1).property (P.nz p.1 p.2)).mem ht he⟩

def point (p : X × {v : Fin n → ℂ // v ≠ 0}) : orbit (nonsplit m w c R T) :=
  Quotient.mk (orbitRel (nonsplit m w c R T)) (P.matrix d hj ht he p)

private theorem continuous_blocks {Y B C D E : Type} [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace E]
    (b : X → B) (c : X → C) (u : Y → D) (f : B → C → D → E)
    (hb : Continuous b) (hc : Continuous c) (hu : Continuous u)
    (hf : Continuous (fun p : B × C × D => f p.1 p.2.1 p.2.2)) :
    Continuous (fun p : X × Y => f (b p.1) (c p.1) (u p.2)) := by
  have h : Continuous (fun p : X × Y => (b p.1,c p.1,u p.2)) :=
    (hb.comp continuous_fst).prodMk ((hc.comp continuous_fst).prodMk (hu.comp continuous_snd))
  exact hf.comp h

theorem continuous_matrix : Continuous (P.matrix d hj ht he) := by
  let b : X → Blocks m S S := fun x => (P.left x).val
  let a : X → Blocks m T T := fun x => (P.right x).val
  let u : {v : Fin n → ℂ // v ≠ 0} → Blocks m S T := fun v => P.lift v.val
  have hb : Continuous b := P.contLeft.subtypeVal
  have ha : Continuous a := P.contRight.subtypeVal
  have hu : Continuous u := P.lift.continuous_of_finiteDimensional.comp continuous_subtypeVal
  have hc := continuous_blocks b a u (d.assemble (m := m)) hb ha hu (d.continuous_assemble m)
  apply Continuous.subtype_mk
  exact hc

theorem continuous_point : Continuous (P.point d hj ht he) := by
  have hm := P.continuous_matrix d hj ht he
  have hq : Continuous (Quotient.mk (orbitRel (nonsplit m w c R T))) := continuous_quotient_mk'
  exact hq.comp hm

variable (hw : Decreasing L w) (hg : Generic L w)

theorem projection (p : X × {v : Fin n → ℂ // v ≠ 0}) :
    factorMap hw hg ht he (P.point d hj ht he p) = P.base p.1 :=
  factorMap_mk hw hg ht he
    (d.present hj (P.left p.1).property (P.right p.1).property (P.nz p.1 p.2))
    (P.matrix d hj ht he p).property

include hw hg in
theorem point_eq (x : X) (v z : {v : Fin n → ℂ // v ≠ 0}) :
    P.point d hj ht he (x,v) = P.point d hj ht he (x,z) ↔ toLines n v = toLines n z := by
  let B := (P.left x).val
  let C := (P.right x).val
  let F := (extensionClass B C).comp P.lift
  have h := (d.assemble_triangular B C (P.lift v.val)).iso_iff_scalar
    (d.assemble_triangular B C (P.lift z.val)) hw hg ht he hj hj
    (P.left x).property (P.right x).property (P.nz x v) (P.nz x z)
  rw [toLines_eq]
  constructor
  · intro hx
    obtain ⟨r,hr,heq⟩ := h.mp (Quotient.exact hx)
    refine ⟨r,hr,(P.bijective x).1 ?_⟩
    rw [map_smul]
    exact heq
  · rintro ⟨r,hr,heq⟩
    apply Quotient.sound
    apply h.mpr
    exact ⟨r,hr,show F v.val = r • F z.val by rw [heq,map_smul]⟩

end BlockFamily
end BLMMRPrimitive.Flags
end
