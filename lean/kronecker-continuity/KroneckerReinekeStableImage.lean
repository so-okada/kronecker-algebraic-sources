import KroneckerReinekeStableLocus
import KroneckerReinekeStableProj
import KroneckerReinekeAffineTests

/-! Identify the target without using the quotient map. It consists
exactly of complex points whose homogeneous prime is the ideal of
vanishing semi-invariants at an effectively stable tuple.

For §2.1, compare King (1994), §3 and Reineke, §3.5. For positive coprime
Kronecker dimensions, `moduli_eq` identifies these points with the stable image.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
namespace Reineke.King
open Reineke.Coordinates KroneckerPublishedModuli KroneckerAllMPublishedDatum

variable {D : Datum}

def support (x : analytic D) : ProjectiveSpectrum (grade D) :=
  (show complexLocus D from x).val

def StablePrime (x : analytic D) : Prop :=
  ∃ M : Ambient D, EffectiveStable (D := D) M ∧
    ∀ i (f : Form D i), homogeneous f ∈ (support x).asHomogeneousIdeal ↔
      value (D := D) f.poly M = 0

theorem stable_prime_iff {m a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (x : analytic (datum m a b)) :
    StablePrime x ↔ ∃ y : stableSpace (datum m a b), underlying y = x := by
  constructor
  · rintro ⟨M,hs,hx⟩
    let L : Matrices (datum m a b) := ⟨M,(effective_stability ha hb hc _).mpr hs⟩
    let h := visible ha hb L
    refine ⟨projection (visible ha hb) L,?_⟩
    apply Subtype.ext
    change point L h = support x
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.ext
    apply DirectSum.AddSubmonoidClass.IsHomogeneous.ext
      (point L h).asHomogeneousIdeal.isHomogeneous (support x).asHomogeneousIdeal.isHomogeneous
    intro i r hr
    change r ∈ (point L h).asHomogeneousIdeal ↔ r ∈ (support x).asHomogeneousIdeal
    rw [vanishes L h hr,← recover hr,eval_form,hx]
    rfl
  · rintro ⟨⟨_,L,h,rfl⟩,rfl⟩
    refine ⟨L.val, (effective_stability ha hb hc _).mp L.property,?_⟩
    intro i f
    change homogeneous f ∈ (point L h).asHomogeneousIdeal ↔ readForm f L = 0
    rw [vanishes L h (homogeneous_mem f),eval_form]

/-- Section 2.1. The subspace of complex points of Proj S represented by
effectively stable tuples. At positive coprime dimensions its Euler characteristic
gives E_m(a,b) in the supplementary analytic form of Theorem 1.1. -/
def moduli (D : Datum) : TopCat.{0} :=
  TopCat.of ↥{x : analytic D | StablePrime x}

theorem stable_set_eq {m a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    stableSet (datum m a b) = {x | StablePrime x} := by
  ext x
  change x ∈ stableSet (datum m a b) ↔ StablePrime x
  rw [stable_prime_iff ha hb hc]
  constructor
  · exact fun h => ⟨⟨x,h⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact (show stableSet (datum m a b) from y).property

theorem moduli_eq {m a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    moduli (datum m a b) = stableSpace (datum m a b) := by
  unfold moduli stableSpace
  rw [stable_set_eq ha hb hc]

/-- Supplement to Theorem 1.1. The stable orbit presentation at positive coprime dimensions. -/
def moduliPresentation (m : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    Presentation (datum m a b) (moduli (datum m a b)) :=
  (moduli_eq (m := m) ha hb hc).symm ▸ presentation m ha hb hc

theorem presentations :
    ∀ m, 3 ≤ m → ∀ a b, 0 < a → 0 < b → Nat.Coprime a b →
      Nonempty (Presentation (datum m a b) (moduli (datum m a b))) :=
  fun m _ _ _ ha hb hc => ⟨moduliPresentation m ha hb hc⟩

end Reineke.King
