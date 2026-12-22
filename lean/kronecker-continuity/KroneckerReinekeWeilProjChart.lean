import KroneckerReinekeWeilMaps
import KroneckerReinekeAffineTests
/-! Compare the point of an affine Proj chart with the value of a
complex scheme morphism on its homogeneous localization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 180000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme HomogeneousLocalization
open Topology TopologicalSpace Set
namespace Reineke.ProjPoints
open KroneckerPublishedModuli Reineke.King
open AlgebraicGeometry.ProjIsoSpecTopComponent
variable {D : Datum}

abbrev Points (D : Datum) := ComplexPoints (base D)
def forget (p : Points D) : analytic D := ⟨p.hom origin,p.hom,p.hom_comp,rfl⟩
def underlying (x : analytic D) : ProjectiveSpectrum (grade D) := (show complexLocus D from x).val
theorem forget_surjective (D : Datum) : Function.Surjective (forget (D := D)) := by
  rintro ⟨x,f,hf,rfl⟩
  exact ⟨⟨f,hf⟩,rfl⟩

variable (D) (g : King.Ring D)
abbrev loc := CommRingCat.of (Away (grade D) g)
def scalar : CommRingCat.of ℂ ⟶ loc D g :=
  CommRingCat.ofHom (scalars D) ≫ CommRingCat.ofHom (fromZeroRingHom (grade D) (.powers g))
abbrev Chart := ComplexPoints (Spec.map (scalar D g))

variable {n : ℕ} (hg : g ∈ grade D n) (hn : 0 < n)
include hg hn in
theorem chart_over :
    Proj.awayι (grade D) g hg hn ≫ base D = Spec.map (scalar D g) := by
  unfold base King.baseMap scalar
  rw [← Category.assoc,Proj.awayι_toSpecZero,Spec.map_comp]

def enter (hg : g ∈ grade D n) (hn : 0 < n) : Chart D g → Points D :=
  ComplexPoints.map _ (chart_over D g hg hn)

include hg hn in
theorem embedding : IsOpenEmbedding (enter D g hg hn) :=
  ComplexPoints.isOpenEmbedding_map_of_isOpenImmersion _ _

include hg hn in
theorem range_enter : Set.range (enter D g hg hn) =
    {p : Points D | g ∉ (underlying (forget p)).asHomogeneousIdeal} := by
  unfold enter
  rw [ComplexPoints.range_map_of_isOpenImmersion,Proj.opensRange_awayι]
  ext p
  exact ComplexPoints.mem_iff (show Cpt from origin)

theorem toSpec_eq :
    (Proj.basicOpenToSpec (grade D) g).toLRSHom =
      ProjectiveSpectrum.Proj.toSpec (grade D) g := by
  refine Eq.trans ?_ (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_apply _ _ _).symm
  dsimp [Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ]
  simp only [Category.assoc, ← Spec.map_comp]
  rfl

include hg hn in
theorem chart_prime (p : Chart D g)
    (h : g ∉ (underlying (forget (enter D g hg hn p))).asHomogeneousIdeal) :
    ProjIsoSpecTopComponent.toSpec (grade D) g
      ⟨underlying (forget (enter D g hg hn p)),h⟩ = p.hom origin := by
  let e := Proj.basicOpenIsoSpec (grade D) g hg hn
  let x := e.inv (p.hom origin)
  have he : e.hom x = p.hom origin := by
    unfold x
    rw [← Scheme.Hom.comp_apply,e.inv_hom_id]
    rfl
  refine Eq.trans ?_ he
  change ProjIsoSpecTopComponent.toSpec (grade D) g x =
    (Proj.basicOpenToSpec (grade D) g).toLRSHom.base x
  rw [toSpec_eq]
  exact (ProjectiveSpectrum.Proj.toSpec_base_apply_eq (grade D) x).symm

def coord (p : Chart D g) (u : Away (grade D) g) : ℂ := Spec.preimage p.hom u

theorem coord_scalar (p : Chart D g) (z : ℂ) :
    coord D g p (fromZeroRingHom (grade D) (.powers g) (scalars D z)) = z := by
  have he := congrArg Spec.preimage p.hom_comp
  rw [Spec.preimage_comp,Spec.preimage_map,Spec.preimage_id] at he
  exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp he) z

include hg hn in
theorem chart_test (p : Chart D g) (q : Away (grade D) g) (V : Set ℂ) :
    (show complexLocus D from forget (enter D g hg hn p)) ∈ affineTest g q V ↔
      coord D g p q ∈ V := by
  have h : g ∉ (underlying (forget (enter D g hg hn p))).asHomogeneousIdeal :=
    (Set.ext_iff.mp (range_enter D g hg hn) _).mp ⟨p,rfl⟩
  have eq (z : ℂ) : q - fromZeroRingHom (grade D) (.powers g) (scalars D z) ∈
      ToSpec.carrier (𝒜 := grade D) (f := g) ⟨underlying (forget (enter D g hg hn p)),h⟩ ↔
      coord D g p q = z := by
    change _ ∈ (show PrimeSpectrum (Away (grade D) g) from
      ProjIsoSpecTopComponent.toSpec (grade D) g
        ⟨underlying (forget (enter D g hg hn p)),h⟩).asIdeal ↔ _
    rw [chart_prime D g hg hn p h]
    have hφ := Spec.map_preimage p.hom
    conv_lhs => rw [← hφ]
    change (Spec.preimage p.hom).hom (q - fromZeroRingHom (grade D) (.powers g) (scalars D z)) = 0 ↔ _
    rw [map_sub,sub_eq_zero]
    change coord D g p q = coord D g p (fromZeroRingHom (grade D) (.powers g) (scalars D z)) ↔ _
    rw [coord_scalar]
  constructor
  · rintro ⟨_,z,hz,he⟩
    rwa [(eq z).mp he]
  · intro hv
    exact ⟨h,_,hv,(eq _).mpr rfl⟩

end Reineke.ProjPoints
