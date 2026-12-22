import KroneckerReinekeAnalyticCharts

/-! The tests defining the complex topology are exactly tests by
elements of the coordinate rings of the standard affine opens. The
prime on each affine chart is Mathlib's Proj-to-Spec prime.

These charts enter the stable-image comparison in §2.1.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
open AlgebraicGeometry HomogeneousLocalization
namespace Reineke.King
open Reineke.Coordinates KroneckerPublishedModuli Set
open AlgebraicGeometry.ProjIsoSpecTopComponent

section General
variable {A : Type} [CommRing A] {𝒜 : ℕ → AddSubgroup A} [GradedRing 𝒜] {g : A}

/-- Vanishing of a regular function minus a constant on an affine chart. -/
theorem affine_value (x : ProjectiveSpectrum.basicOpen 𝒜 g)
    (p : NumDenSameDeg 𝒜 (.powers g)) (z : 𝒜 0) :
    HomogeneousLocalization.mk p - fromZeroRingHom 𝒜 (.powers g) z ∈ ToSpec.carrier x ↔
      (p.num : A) - (z : A) * (p.den : A) ∈ x.val.asHomogeneousIdeal := by
  let c : NumDenSameDeg 𝒜 (.powers g) := ⟨0,z,1,one_mem _⟩
  rw [sub_eq_add_neg]
  change HomogeneousLocalization.mk (p + -c) ∈ ToSpec.carrier x ↔ _
  rw [ToSpec.mk_mem_carrier,NumDenSameDeg.num_add,NumDenSameDeg.num_neg,
    NumDenSameDeg.den_neg]
  change (p.den : A) * -(z : A) + 1 * (p.num : A) ∈ x.val.asHomogeneousIdeal ↔ _
  rw [one_mul,mul_neg,mul_comm (p.den : A),add_comm,sub_eq_add_neg]

end General

variable {D : Datum}

def affineTest (g : Ring D) (q : Away (grade D) g) (W : Set ℂ) : Set (complexLocus D) :=
  {x | ∃ hx : g ∉ x.val.asHomogeneousIdeal, ∃ z ∈ W,
    q - fromZeroRingHom (grade D) (.powers g) (scalars D z) ∈
      ToSpec.carrier (𝒜 := grade D) (f := g) ⟨x.val,hx⟩}

def affineBasis (D : Datum) : Set (Set (complexLocus D)) :=
  {U | ∃ (n : ℕ) (g : Ring D), 0 < n ∧ g ∈ grade D n ∧
    ∃ (q : Away (grade D) g) (W : Set ℂ), IsOpen W ∧ U = affineTest g q W}

theorem affine_mk (g : Ring D) (p : NumDenSameDeg (grade D) (.powers g)) (W : Set ℂ)
    (x : complexLocus D) :
    x ∈ affineTest g (HomogeneousLocalization.mk p) W ↔
      g ∉ x.val.asHomogeneousIdeal ∧ ∃ z ∈ W,
        (p.num : Ring D) - algebraMap ℂ (Ring D) z * (p.den : Ring D) ∈
          x.val.asHomogeneousIdeal := by
  constructor
  · rintro ⟨h,z,hz,he⟩
    exact ⟨h,z,hz,(affine_value ⟨x.val,h⟩ p (scalars D z)).mp he⟩
  · rintro ⟨h,z,hz,he⟩
    exact ⟨h,z,hz,(affine_value ⟨x.val,h⟩ p (scalars D z)).mpr he⟩

theorem equal_tests (D : Datum) : tests D = affineBasis D := by
  ext U
  constructor
  · rintro ⟨r,W,hW,rfl⟩
    let p : NumDenSameDeg (grade D) (.powers (homogeneous r.den)) :=
      ⟨r.n,⟨_,homogeneous_mem r.num⟩,⟨_,homogeneous_mem r.den⟩,⟨1,pow_one _⟩⟩
    exact ⟨r.n,_,r.positive,homogeneous_mem r.den,HomogeneousLocalization.mk p,W,hW,
      Set.ext fun x => (affine_mk _ p W x).symm⟩
  · rintro ⟨n,g,hn,hg,q,W,hW,rfl⟩
    obtain ⟨p,rfl⟩ := HomogeneousLocalization.mk_surjective q
    let a := (p.num : Ring D)
    let b := (p.den : Ring D)
    have ha : a * g ∈ grade D (p.deg+n) := SetLike.mul_mem_graded p.num.property hg
    have hb : b * g ∈ grade D (p.deg+n) := SetLike.mul_mem_graded p.den.property hg
    let r : Ratio D := ⟨p.deg+n,Nat.add_pos_right _ hn,
      extract (a*g) (p.deg+n),extract (b*g) (p.deg+n)⟩
    refine ⟨r,W,hW,?_⟩
    ext x
    rw [affine_mk]
    change (g ∉ x.val.asHomogeneousIdeal ∧ ∃ z ∈ W,
      a - algebraMap ℂ (Ring D) z * b ∈ x.val.asHomogeneousIdeal) ↔
      (homogeneous (extract (b*g) (p.deg+n)) ∉ x.val.asHomogeneousIdeal ∧ ∃ z ∈ W,
        homogeneous (extract (a*g) (p.deg+n)) - algebraMap ℂ (Ring D) z *
          homogeneous (extract (b*g) (p.deg+n)) ∈ x.val.asHomogeneousIdeal)
    rw [recover ha, recover hb]
    let J := x.val.asHomogeneousIdeal.toIdeal
    have hp : J.IsPrime := x.val.isPrime
    have hden : b*g ∉ J ↔ g ∉ J := by
      obtain ⟨k,hk : g^k = b⟩ := p.den_mem
      rw [← hk,← pow_succ,hp.pow_mem_iff_mem _ (Nat.succ_pos k)]
    change (g ∉ J ∧ ∃ z ∈ W, a - algebraMap ℂ (Ring D) z * b ∈ J) ↔
      (b*g ∉ J ∧ ∃ z ∈ W, a*g - algebraMap ℂ (Ring D) z * (b*g) ∈ J)
    rw [hden]
    apply and_congr_right
    intro h
    apply exists_congr
    intro z
    have hs (u v : Ring D) : (u-v)*g = u*g-v*g := sub_mul u v g
    rw [← mul_assoc, ← hs,hp.mul_mem_iff_mem_or_mem,or_iff_left h]

end Reineke.King
