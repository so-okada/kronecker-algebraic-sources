import KroneckerReinekeStableLimit
import KroneckerReinekeStableImage
import KroneckerReinekeProjBundle

/-! Reduction for a general quiver. Numerical and effective stability
coincide under visibility and semistable separation.

Compare King (1994), Proposition 3.1, for the equivalence of numerical
and character stability. The internal weight is the negative of King's.
Here `effective_iff` treats the stable case. For a nonzero dimension
vector and a balanced weight, `Reineke.Expansion.effective` applies it
using `Reineke.Expansion.visible` and `Reineke.Expansion.separates`. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
namespace Reineke.King
open Reineke.Coordinates KroneckerPublishedModuli KroneckerRingQuiverFamilies
open KingWalterExperiment KingDimcaExperiment
variable {D : Datum} (hz : Nonzero D) (hb : Balanced D)
    (vis : ∀ M : Matrices D, Visible M) (sep : SeparatesSemistable D)

include hb in
theorem numerical_semi {M : Ambient D} (h : CharacterSemistable (D := D) M) :
    Semi D M := by
  obtain ⟨n,hn,f,hf⟩ := h
  refine ⟨hb,?_⟩
  intro U _ _
  obtain ⟨W⟩ := subrep_hasMatrixWitness D.source D.target D.dimension M U
  exact nonpositive f hn M hf W

include hb sep in
theorem closed_by_separation (M : Matrices D) : ClosedOrbit (D := D) M.val := by
  refine ⟨{p | ∃ n, ∃ f : Form D n, f.poly = p ∧ readForm f M = 0},?_⟩
  intro A hA
  constructor
  · rintro ⟨g,rfl⟩ _ ⟨n,f,rfl,hf⟩
    change value (D := D) f.poly (gauge D.source D.target D.dimension g M.val) = 0
    rw [f.law,show value (D := D) f.poly M.val = 0 from hf,mul_zero]
  · intro h
    by_contra ho
    obtain ⟨r,_,hv,hn⟩ := sep M A (numerical_semi hb hA) ho
    exact hn (h r.num.poly ⟨r.n,r.num,rfl,hv⟩)

include hz hb vis sep
theorem effective_iff (M : Ambient D) : stableAt D M ↔ EffectiveStable (D := D) M := by
  refine ⟨fun h => ?_,effective_numerical hb⟩
  let L : Matrices D := ⟨M,h⟩
  exact ⟨vis L,closed_by_separation hb sep L,stabilizer_scalar D hz L⟩

theorem prime_iff (x : analytic D) :
    StablePrime x ↔ ∃ y : stableSpace D, underlying y = x := by
  constructor
  · rintro ⟨M,hs,hx⟩
    let L : Matrices D := ⟨M,(effective_iff hz hb vis sep _).mpr hs⟩
    let h := vis L
    refine ⟨projection vis L,?_⟩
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
    refine ⟨L.val,(effective_iff hz hb vis sep _).mp L.property,?_⟩
    intro i f
    change homogeneous f ∈ (point L h).asHomogeneousIdeal ↔ readForm f L = 0
    rw [vanishes L h (homogeneous_mem f),eval_form]

theorem moduli_eq_image : moduli D = stableSpace D := by
  have he : stableSet D = {x | StablePrime x} := by
    ext x
    change x ∈ stableSet D ↔ StablePrime x
    rw [prime_iff hz hb vis sep]
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact (show stableSet D from y).property⟩
  unfold moduli stableSpace
  rw [he]

omit hz hb vis sep

def gitPresentation (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (vis : ∀ M : Matrices D, Visible M) (sep : SeparatesSemistable D) :
    Presentation D (moduli D) :=
  let P := semistablePresentation ha hb sep
  (moduli_eq_image hz hb vis sep).symm ▸ presentation_of_coordinates vis P.quotient P.fibers

theorem git_principal (hz : Nonzero D) (ha : Acyclic D) (hb : Balanced D)
    (vis : ∀ M : Matrices D, Visible M) (sep : SeparatesSemistable D) :
    Bundle.Principal D (gitPresentation hz ha hb vis sep).project :=
  Bundle.principal _ hz

end Reineke.King
