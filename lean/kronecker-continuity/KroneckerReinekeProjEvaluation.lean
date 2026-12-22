import KroneckerReinekeSemiInvariantRing

/-! A nonvanishing homogeneous form defines an actual morphism
Spec ℂ → Proj. Pulling back the standard opens computes its support.

These charts enter the stable-image comparison in §2.1.
The Lean source is the Reineke experiment documented in ../REINEKE.md. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
open CategoryTheory AlgebraicGeometry

namespace Reineke.King
open Reineke.Coordinates KroneckerPublishedModuli Polynomial

variable {D : Datum} {n : ℕ}

abbrev Cpt := Spec (CommRingCat.of ℂ)

def eval (M : Matrices D) : Ring D →+* ℂ :=
  (MvPolynomial.eval (entries (D := D) M.val)).comp
    ((Polynomial.evalRingHom (1 : Poly D)).comp (algebra D).val.toRingHom)

theorem eval_form (M : Matrices D) (f : Form D n) :
    eval M (homogeneous f) = readForm f M := by
  change MvPolynomial.eval _ (Polynomial.eval 1 (monomial n f.poly)) = _
  rw [Polynomial.eval_monomial,one_pow,mul_one]
  rfl

def Visible (M : Matrices D) : Prop :=
  ∃ n, 0 < n ∧ ∃ f : Form D n, readForm f M ≠ 0

def origin : PrimeSpectrum ℂ := ⟨⊥,inferInstance⟩

section General
variable {A : Type} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]
  (f : A →+* ℂ)

def sections : A →+* Γ(Cpt, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.comp f

def hasSupport : Prop := ∃ i, 0 < i ∧ ∃ r ∈ 𝒜 i, f r ≠ 0

variable (h : hasSupport 𝒜 f)

include h in
theorem covers :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map (sections f) = ⊤ := by
  obtain ⟨i,hi,r,hr,hn⟩ := h
  have hu := isUnit_iff_ne_zero.mpr hn
  have hmem : r ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ hi hr
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hmem)
    (hu.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)

def sectionPoint : Cpt ⟶ Proj 𝒜 :=
  Proj.fromOfGlobalSections 𝒜 (X := Cpt) (sections f) (covers 𝒜 f h)

theorem support_formula {r : A} (hn : 0 < n) (hr : r ∈ 𝒜 n) :
    r ∉ (show ProjectiveSpectrum 𝒜 from sectionPoint 𝒜 f h origin).asHomogeneousIdeal ↔
      f r ≠ 0 := by
  have he := Proj.fromOfGlobalSections_preimage_basicOpen 𝒜
    (X := Cpt) (sections f) (covers 𝒜 f h) hn hr
  have he' : sections f r = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (f r) := rfl
  rw [he',basicOpen_eq_of_affine] at he
  exact Iff.of_eq (congrArg (fun U : Cpt.Opens => (show Cpt from origin) ∈ U) he)

def baseMap (c : ℂ →+* 𝒜 0) : Proj 𝒜 ⟶ Cpt :=
  Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom c)

theorem section_over (c : ℂ →+* 𝒜 0) (hc : ∀ z, f (c z) = z) :
    sectionPoint 𝒜 f h ≫ baseMap 𝒜 c = 𝟙 Cpt := by
  unfold sectionPoint baseMap
  rw [← Category.assoc, Proj.fromOfGlobalSections_toSpecZero, Category.assoc, ← Spec.map_comp]
  have he : CommRingCat.ofHom c ≫
      CommRingCat.ofHom ((sections f).comp (algebraMap (𝒜 0) A)) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (hc z)
  rw [he]
  exact toSpecΓ_SpecMap_ΓSpecIso_inv _

end General

theorem supported {M : Matrices D} (h : Visible M) :
    @hasSupport (Ring D) (inferInstanceAs (CommRing (Ring D))) (grade D) (eval M) := by
  obtain ⟨i,hi,f,hf⟩ := h
  exact ⟨i,hi,_,homogeneous_mem f,by rwa [eval_form]⟩

def morphism (M : Matrices D) (h : Visible M) : Cpt ⟶ scheme D :=
  @sectionPoint (Ring D) (inferInstanceAs (CommRing (Ring D))) (grade D) (inferInstanceAs (GradedRing (grade D))) (eval M) (@supported D M h)

def point (M : Matrices D) (h : Visible M) : ProjectiveSpectrum (grade D) :=
  morphism M h origin

theorem avoids (M : Matrices D) (h : Visible M)
    (hn : 0 < n) {r : Ring D} (hr : r ∈ grade D n) :
    r ∉ (point M h).asHomogeneousIdeal ↔ eval M r ≠ 0 :=
  @support_formula n (Ring D) (inferInstanceAs (CommRing (Ring D))) (grade D) (inferInstanceAs (GradedRing (grade D))) (eval M) (@supported D M h) r hn hr

end Reineke.King
