import KroneckerRWTorusAction
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.CompactlyGenerated.Basic

/-! A single scaling of infinite order detects a grading of any stable
complex representation. Generalized eigenspaces avoid a semisimplicity
hypothesis on the chosen intertwiner. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TorusLocalization
open KroneckerFiniteQuiverHom Module
attribute [local instance] Classical.decEq Classical.propDecidable

variable {V A : Type} {s t : A → V} {d : V → ℕ}
  {R : Representation s t d} {w : A → ℤ} {q : ℂ}

/-- A grading of the actual vector spaces, with each arrow homogeneous. -/
structure Grading (R : Representation s t d) (w : A → ℤ) where
  part : ∀ v, ℤ → Submodule ℂ (Space (d v))
  independent : ∀ v, iSupIndep (part v)
  total : ∀ v, ⨆ n, part v n = ⊤
  homogeneous : ∀ e n x, x ∈ part (s e) n → R.arrow e x ∈ part (t e) (n + w e)

namespace Covariant
variable (F : Covariant R w q)

abbrev op (v : V) : End ℂ (Space (d v)) := (F.g v).toLinearMap

/-- Along e a generalized eigenvalue is multiplied by q raised to w(e). -/
theorem generalized (e : A) (μ : ℂ) (x : Space (d (s e)))
    (hx : x ∈ (F.op (s e)).maxGenEigenspace μ) :
    R.arrow e x ∈ (F.op (t e)).maxGenEigenspace (q ^ w e * μ) := by
  have h : (F.op (t e)).comp (R.arrow e) =
      (R.arrow e).comp (q ^ w e • F.op (s e)) := by
    apply LinearMap.ext
    intro y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul]
    exact F.arrow e y
  exact End.mapsTo_genEigenspace_of_comp (R.arrow e) h _ ⊤
    (End.genEigenspace_le_smul (F.op (s e)) μ (q ^ w e) ⊤ hx)

def block (S : Set ℂ) (v : V) : Submodule ℂ (Space (d v)) :=
  ⨆ μ ∈ S, (F.op v).maxGenEigenspace μ

theorem block_mem {S : Set ℂ} {μ : ℂ} (hμ : μ ∈ S) (v : V) :
    (F.op v).maxGenEigenspace μ ≤ F.block S v :=
  le_iSup₂_of_le μ hμ le_rfl

theorem split (S : Set ℂ) (v : V) : IsCompl (F.block S v) (F.block Sᶜ v) := by
  refine ⟨(F.op v).independent_maxGenEigenspace.disjoint_biSup_biSup disjoint_compl_right, ?_⟩
  rw [codisjoint_iff, ← top_le_iff, ← (F.op v).iSup_maxGenEigenspace_eq_top]
  refine iSup_le fun μ => ?_
  by_cases h : μ ∈ S
  · exact (F.block_mem h v).trans le_sup_left
  · exact (F.block_mem (S := Sᶜ) h v).trans le_sup_right

theorem invariant (S : Set ℂ) (hS : ∀ e μ, μ ∈ S → q ^ w e * μ ∈ S)
    (e : A) (x : Space (d (s e))) (hx : x ∈ F.block S (s e)) :
    R.arrow e x ∈ F.block S (t e) := by
  have hle : F.block S (s e) ≤ (F.block S (t e)).comap (R.arrow e) := by
    refine iSup₂_le fun μ hμ y hy => ?_
    exact F.block_mem (hS e μ hμ) _ (F.generalized e μ y hy)
  exact hle hx

/-- Projection onto an invariant union of spectral blocks commutes with the quiver. -/
def projector (S : Set ℂ) (hS : ∀ e μ, q ^ w e * μ ∈ S ↔ μ ∈ S) : Morphism R R where
  map v := (F.block S v).projection (F.block Sᶜ v) (F.split S v)
  commutes := by
    intro e x
    have hx : x ∈ F.block S (s e) ⊔ F.block Sᶜ (s e) := by
      rw [(F.split S (s e)).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    have hy' := F.invariant S (fun a μ => (hS a μ).mpr) e y hy
    have hz' := F.invariant Sᶜ (fun a μ => mt (hS a μ).mp) e z hz
    simp only [map_add, Submodule.projection_apply_of_mem_left (F.split S _) hy',
      Submodule.projection_apply_of_mem_right (F.split S _) hz',
      Submodule.projection_apply_of_mem_left (F.split S _) hy,
      Submodule.projection_apply_of_mem_right (F.split S _) hz, add_zero]

theorem block_top [Fintype V] {θ : V → ℤ} (hR : Stable θ R)
    (S : Set ℂ) (hS : ∀ e μ, q ^ w e * μ ∈ S ↔ μ ∈ S)
    {v : V} {x : Space (d v)} (hx : x ∈ F.block S v) (hn : x ≠ 0) (u : V) :
    F.block S u = ⊤ := by
  have hne : (F.projector S hS).map ≠ 0 := by
    intro h
    have hz := LinearMap.congr_fun (congrFun h v) x
    exact hn ((Submodule.projection_apply_of_mem_left (F.split S v) hx).symm.trans hz)
  have hu := (stable_nonzero_vertex_bijective hR hR (F.projector S hS) hne u).2
  exact (Submodule.range_projection (F.split S u)).symm.trans (LinearMap.range_eq_top.mpr hu)

def spectrumOrbit (q μ : ℂ) : Set ℂ := Set.range fun n : ℤ => q ^ n * μ

theorem orbit_closed (hq : q ≠ 0) (μ : ℂ) (n : ℤ) (c : ℂ) :
    q ^ n * c ∈ spectrumOrbit q μ ↔ c ∈ spectrumOrbit q μ := by
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨-n+j, ?_⟩
    change q ^ j * μ = q ^ n * c at hj
    change q ^ (-n+j) * μ = c
    rw [zpow_add₀ hq, mul_assoc, hj, zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ hq)]
  · rintro ⟨j,rfl⟩
    refine ⟨n+j, ?_⟩
    change q ^ (n+j) * μ = q ^ n * (q ^ j * μ)
    rw [zpow_add₀ hq, mul_assoc]

theorem grading [Fintype V] {θ : V → ℤ} (hR : Stable θ R)
    (hd : ∃ v, 0 < d v) (hq : q ≠ 0) (hi : Function.Injective (fun n : ℤ => q ^ n))
    (F : Covariant R w q) : Nonempty (Grading R w) := by
  obtain ⟨u,hu⟩ := hd
  let : Nonempty (Fin (d u)) := ⟨⟨0,hu⟩⟩
  obtain ⟨μ,hμ⟩ := End.exists_eigenvalue (F.op u)
  obtain ⟨x,hx⟩ := hμ.exists_hasEigenvector
  have hn : μ ≠ 0 := by
    intro hz
    have he := hx.apply_eq_smul
    rw [hz, zero_smul] at he
    exact hx.2 ((F.g u).injective (he.trans (map_zero (F.g u)).symm))
  have hm : μ ∈ spectrumOrbit q μ := ⟨0,by simp⟩
  have htop := F.block_top hR (spectrumOrbit q μ) (fun e => orbit_closed hq μ (w e))
    (F.block_mem hm u (End.eigenspace_le_maxGenEigenspace hx.1)) hx.2
  refine ⟨⟨fun v n => (F.op v).maxGenEigenspace (q ^ n * μ), ?_, ?_, ?_⟩⟩
  · intro v
    exact (F.op v).independent_maxGenEigenspace.comp
      (f := fun n : ℤ => q ^ n * μ) (fun _ _ h => hi (mul_right_cancel₀ hn h))
  · intro v
    apply top_unique
    rw [← htop v]
    refine iSup₂_le ?_
    rintro _ ⟨n,rfl⟩
    exact le_iSup (fun j : ℤ => (F.op v).maxGenEigenspace (q ^ j * μ)) n
  · intro e n y hy
    rw [add_comm, zpow_add₀ hq, mul_assoc]
    exact F.generalized e _ y hy

end Covariant

def two : ℂˣ := Units.mk0 2 (by norm_num)

theorem powers_injective : Function.Injective (fun n : ℤ => (2 : ℂ) ^ n) := by
  intro i j he
  have hh := congrArg norm he
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  simpa only [norm_zpow, Complex.norm_two] using hh

/-- It suffices to use the action at 2 to obtain an integer grading. -/
theorem fixed_grading (D : KroneckerPublishedModuli.Datum) (w : D.A → ℤ)
    (M : St D) (hd : ∃ v, 0 < D.dimension v)
    (h : act D w two (quotientMap D M) = quotientMap D M) :
    Nonempty (Grading (linear D M.val) w) := by
  obtain ⟨F⟩ := covariant_of_act_eq D w M two h
  exact Covariant.grading M.property hd two.ne_zero powers_injective F

end TorusLocalization
