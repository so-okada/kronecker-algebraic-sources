import Mathlib.RingTheory.Polynomial.Basic
import DenseRegularOrbits

/-!
# Drop in polynomial degree

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set MvPolynomial

variable {σ : Type}

def HasPolynomialPatch (H : Set (σ → ℝ)) : Prop :=
  ∀ S : Set (σ → ℝ), S.Nonempty → ∃ p : MvPolynomial σ ℝ,
    (∃ x ∈ S, eval x p ≠ 0) ∧ ∀ y ∈ S, eval y p ≠ 0 →
      ∃ U : Set (σ → ℝ), IsOpen U ∧ y ∈ U ∧ ∀ z ∈ S, z ∈ U → (z ∈ H ↔ y ∈ H)

theorem atom_patch (p : MvPolynomial σ ℝ) (P : ℝ → Prop)
    (hp : ∀ a : ℝ, a ≠ 0 → ∃ U : Set ℝ, IsOpen U ∧ a ∈ U ∧ ∀ b ∈ U, P b ↔ P a) :
    HasPolynomialPatch {x | P (eval x p)} := by
  intro S hs
  by_cases h : ∃ x ∈ S, eval x p ≠ 0
  · refine ⟨p, h, ?_⟩
    intro y _ hy
    obtain ⟨U, hu, ha, hb⟩ := hp _ hy
    exact ⟨_, hu.preimage p.continuous_eval, ha, fun z _ hz => hb _ hz⟩
  · push Not at h
    obtain ⟨x, hx⟩ := hs
    refine ⟨1, ⟨x, hx, by simp⟩, ?_⟩
    intro y hy _
    refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    intro z hz _
    change P (eval z p) ↔ P (eval y p)
    rw [h z hz, h y hy]

theorem polynomial_patch {H : Set (σ → ℝ)} (h : TauCeti.IsSemialgebraic H) :
    HasPolynomialPatch H := by
  refine TauCeti.IsSemialgebraic.induction (motive := HasPolynomialPatch) ?_ ?_ ?_ ?_ h
  · intro p
    apply atom_patch p (fun a => a = 0)
    intro a ha
    exact ⟨{0}ᶜ, isClosed_singleton.isOpen_compl, ha, fun _ hb => iff_of_false hb ha⟩
  · intro p
    apply atom_patch p (fun a => 0 < a)
    intro a ha
    rcases lt_or_gt_of_ne ha with hn | hp
    · exact ⟨Iio 0, isOpen_Iio, hn, fun _ hb =>
        iff_of_false (not_lt.mpr (le_of_lt hb)) (not_lt.mpr hn.le)⟩
    · exact ⟨Ioi 0, isOpen_Ioi, hp, fun _ hb => iff_of_true hb hp⟩
  · intro A _ ih S hs
    obtain ⟨p, hp, hu⟩ := ih S hs
    refine ⟨p, hp, ?_⟩
    intro y hy hpy
    obtain ⟨U, ho, hm, he⟩ := hu y hy hpy
    exact ⟨U, ho, hm, fun z hz hzu => not_congr (he z hz hzu)⟩
  · intro A B _ _ ih jh S hs
    obtain ⟨p, ⟨x, hx, hp⟩, hu⟩ := ih S hs
    let W := {z : σ → ℝ | eval z p ≠ 0}
    have hw : IsOpen W := isClosed_eq p.continuous_eval
      (continuous_const (y := (0 : ℝ))) |>.isOpen_compl
    obtain ⟨q, ⟨v, hv, hq⟩, ht⟩ := jh (S ∩ W) ⟨x, hx, hp⟩
    refine ⟨p * q, ⟨v, hv.1, by rw [map_mul]; exact mul_ne_zero hv.2 hq⟩, ?_⟩
    intro y hy he
    rw [map_mul] at he
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp he
    obtain ⟨U, ho, hm, he₁⟩ := hu y hy ha
    obtain ⟨V, hv', hn, he₂⟩ := ht y ⟨hy, ha⟩ hb
    refine ⟨U ∩ (V ∩ W), ho.inter (hv'.inter hw), ⟨hm, hn, ha⟩, ?_⟩
    rintro z hz ⟨hzu, hzv, hzw⟩
    exact or_congr (he₁ z hz hzu) (he₂ z ⟨hz, hzw⟩ hzv)

theorem polynomial_drop {H S : Set (σ → ℝ)} (h : TauCeti.IsSemialgebraic H)
    (hs : S.Nonempty) (hsub : H ⊆ S)
    (hd : ∀ U : Set (σ → ℝ), IsOpen U → (S ∩ U).Nonempty → ∃ z ∈ S ∩ U, z ∉ H) :
    ∃ p : MvPolynomial σ ℝ, (∃ x ∈ S, eval x p ≠ 0) ∧ ∀ y ∈ H, eval y p = 0 := by
  obtain ⟨p, hp, hu⟩ := polynomial_patch h S hs
  refine ⟨p, hp, ?_⟩
  intro y hy
  by_contra hpy
  obtain ⟨U, ho, hm, he⟩ := hu y (hsub hy) hpy
  obtain ⟨z, ⟨hz, hw⟩, hn⟩ := hd U ho ⟨y, hsub hy, hm⟩
  exact hn ((he z hz hw).mpr hy)

#print axioms KingDimcaExperiment.polynomial_patch
#print axioms KingDimcaExperiment.polynomial_drop

def vanishing (S : Set (σ → ℝ)) : Ideal (MvPolynomial σ ℝ) where
  carrier := {p | ∀ x ∈ S, eval x p = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro a b ha hb x hx
    rw [map_add, ha x hx, hb x hx, zero_add]
  smul_mem' := by
    intro a b hb x hx
    rw [smul_eq_mul, map_mul, hb x hx, mul_zero]

theorem vanishing_strict {H S : Set (σ → ℝ)} (h : TauCeti.IsSemialgebraic H)
    (hs : S.Nonempty) (hsub : H ⊆ S)
    (hd : ∀ U : Set (σ → ℝ), IsOpen U → (S ∩ U).Nonempty → ∃ z ∈ S ∩ U, z ∉ H) :
    vanishing S < vanishing H := by
  obtain ⟨p, ⟨x, hx, hp⟩, hh⟩ := polynomial_drop h hs hsub hd
  exact lt_of_le_not_ge (fun _ ha y hy => ha y (hsub hy))
    (fun hle => hp (hle (show p ∈ vanishing H from hh) x hx))

theorem vanishing_wf [Fintype σ] :
    WellFounded (fun H S : Set (σ → ℝ) => vanishing S < vanishing H) :=
  InvImage.wf vanishing (wellFounded_gt : WellFounded
    ((· > ·) : Ideal (MvPolynomial σ ℝ) → Ideal (MvPolynomial σ ℝ) → Prop))

open KroneckerCanonicalStableOrbit
variable {V A : Type} [Fintype V] [Fintype A] (s t : A → V) (d : V → ℕ) (θ : V → ℤ)
local notation "I" => RealRepresentationEntry s t d
local notation "S" => realStableLocus s t d θ
local notation "R" => realStableOrbitLocus s t d θ
local notation "B" => exceptionalSet s t d θ
local notation "P" => realProject s t d θ

def exceptionalLocus : Set (I → ℝ) :=
  {x | ∃ y, Sum.elim x y ∈ R ∧ y ∈ B}

theorem exceptionalLocus_semi : TauCeti.IsSemialgebraic (exceptionalLocus s t d θ) := by
  have h := (realStableOrbitLocus_isSemialgebraic s t d θ).inter
    ((exceptionalSet_semi s t d θ).preimage_comp Sum.inr)
  convert h.compl.setOf_forall_sumElim.compl using 1
  ext x
  simp [exceptionalLocus, Function.comp_def]

theorem exceptionalLocus_iff (x : S) :
    x.val ∈ exceptionalLocus s t d θ ↔ P x ∈ exceptionalOrbits s t d θ := by
  constructor
  · rintro ⟨y, hy, hb⟩
    rw [← exceptional_image] at hb
    obtain ⟨z, hz, rfl⟩ := hb
    obtain ⟨_, he⟩ := (realFiber_iff s t d θ x _).mp hy
    exact ⟨z, hz, he.symm⟩
  · rintro ⟨z, hz, he⟩
    exact ⟨z.val.val, (realFiber_iff s t d θ x _).mpr ⟨z.val.property, he.symm⟩, hz⟩

theorem exceptional_vanishing_strict (hs : (S).Nonempty) :
    vanishing (S) < vanishing (exceptionalLocus s t d θ) := by
  apply vanishing_strict (exceptionalLocus_semi s t d θ) hs
  · rintro x ⟨y, hy, _⟩
    exact hy.choose
  intro U hu hne
  obtain ⟨x, hx, hxu⟩ := hne
  have hop : IsOpenMap P :=
    (isOpen_project s t d θ).comp (stableRealHomeomorph s t d θ).isOpenMap
  let W := (Subtype.val : S → I → ℝ) ⁻¹' U
  have hw : IsOpen (P '' W) := hop W (hu.preimage continuous_subtypeVal)
  have hm : P ⟨x, hx⟩ ∈ P '' W := ⟨⟨x, hx⟩, hxu, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hn⟩ :=
    mem_closure_iff.mp (regular_orbits_dense s t d θ (P ⟨x, hx⟩)) _ hw hm
  exact ⟨z.val, ⟨z.property, hz⟩, fun h => hn ((exceptionalLocus_iff s t d θ z).mp h)⟩

end KingDimcaExperiment
#print axioms KingDimcaExperiment.vanishing_strict
#print axioms KingDimcaExperiment.vanishing_wf
#print axioms KingDimcaExperiment.exceptionalLocus_semi
#print axioms KingDimcaExperiment.exceptionalLocus_iff
#print axioms KingDimcaExperiment.exceptional_vanishing_strict
