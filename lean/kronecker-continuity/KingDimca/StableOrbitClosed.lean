import KroneckerCanonicalStableOrbit
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Maps.Proper.Basic

/-!
The first King--Dimca experiment: the actual stable matrix orbit relation is
closed. The proof uses a compact sphere of vertex matrices and the existing
stable-isomorphism theorem. It includes the zero dimension vector.

This file does not construct a semialgebraic quotient or prove homology
finiteness. The production source files are imported without modification.
-/

noncomputable section
set_option autoImplicit false

namespace KingDimcaExperiment

open KroneckerRingQuiverFamilies KroneckerStableOrbitEuler
open scoped Matrix.Norms.Elementwise

/-- Project a closed equation through a compact parameter set. -/
theorem isClosed_exists_mem_compact_eq {X E Y : Type*}
    [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y] [T2Space Y]
    (K : Set E) (hK : IsCompact K) (F : X × E → Y) (hF : Continuous F) (y : Y) :
    IsClosed {x : X | ∃ e : E, e ∈ K ∧ F (x, e) = y} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let incidence : Set (X × K) := {p | F (p.1, p.2.val) = y}
  have hcont : Continuous (fun p : X × K => F (p.1, p.2.val)) :=
    hF.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hc : IsClosed incidence := isClosed_eq hcont continuous_const
  have heq : Prod.fst '' incidence = {x : X | ∃ e : E, e ∈ K ∧ F (x, e) = y} := by
    ext x
    constructor
    · rintro ⟨⟨z, e⟩, he, rfl⟩
      exact ⟨e.val, e.property, he⟩
    · rintro ⟨e, heK, he⟩
      exact ⟨(x, ⟨e, heK⟩), he, rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace incidence hc

variable {V A : Type} (s t : A → V) (d : V → ℕ)

/-- A matrix intertwiner defines a morphism of the existing representations. -/
def morphismOfCommutation (M N : Family s t d ℂ) (f : VertexMap d ℂ)
    (hf : commutation s t d M N f = 0) :
    KroneckerFiniteQuiverHom.Morphism
      (toRepresentation s t d M) (toRepresentation s t d N) where
  map v := Matrix.toLin' (f v)
  commutes := by
    intro a x
    have ha : f (t a) * M a = N a * f (s a) :=
      sub_eq_zero.mp (congrFun hf a)
    change Matrix.toLin' (f (t a)) (Matrix.toLin' (M a) x) =
      Matrix.toLin' (N a) (Matrix.toLin' (f (s a)) x)
    simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, LinearMap.comp_apply] using
      congrArg (fun B => Matrix.toLin' B x) ha

theorem morphismOfCommutation_nonzero (M N : Family s t d ℂ)
    (f : VertexMap d ℂ) (hf : commutation s t d M N f = 0) (hne : f ≠ 0) :
    (morphismOfCommutation s t d M N f hf).map ≠ 0 := by
  intro hz
  apply hne
  funext v
  apply Matrix.toLin'.injective
  have hv : Matrix.toLin' (f v) = 0 := congrFun hz v
  simpa using hv

/-- Multiply every vertex matrix by the same complex scalar. -/
theorem commutation_smul (M N : Family s t d ℂ) (f : VertexMap d ℂ) (c : ℂ) :
    commutation s t d M N (c • f) = c • commutation s t d M N f := by
  funext a
  simp only [commutation, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem gauge_vertexMap_nonzero (hd : ∃ v, d v ≠ 0) (g : Gauge d ℂ) :
    (fun v => (g v).val) ≠ (0 : VertexMap d ℂ) := by
  classical
  obtain ⟨v, hv⟩ := hd
  intro hz
  have hgv : (g v).val = 0 := congrFun hz v
  let i : Fin (d v) := ⟨0, Nat.pos_of_ne_zero hv⟩
  have hzero : (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ) = 0 := by
    rw [← (g v).val_inv, hgv, zero_mul]
  have hentry := congrArg (fun B => B i i) hzero
  simp at hentry

theorem continuous_commutation :
    Continuous (fun p : (Family s t d ℂ × Family s t d ℂ) × VertexMap d ℂ =>
      commutation s t d p.1.1 p.1.2 p.2) := by
  apply continuous_pi
  intro a
  exact (((continuous_apply (t a)).comp continuous_snd).matrix_mul
    ((continuous_apply a).comp (continuous_fst.comp continuous_fst))).sub
    (((continuous_apply a).comp (continuous_snd.comp continuous_fst)).matrix_mul
      ((continuous_apply (s a)).comp continuous_snd))

variable [Fintype V]

/-- Existence of a unit-norm intertwiner, in the full matrix parameter space.
The norm is the supremum of the absolute values of all vertex-matrix entries. -/
def unitIntertwinerLocus : Set (Family s t d ℂ × Family s t d ℂ) :=
  {p | ∃ f : VertexMap d ℂ, ‖f‖ = 1 ∧ commutation s t d p.1 p.2 f = 0}

/-- Compactness is used only in the vertex-matrix factor. The two representation
parameters range over the entire ambient matrix space. -/
theorem isClosed_unitIntertwinerLocus : IsClosed (unitIntertwinerLocus s t d) := by
  classical
  let : T2Space (Family s t d ℂ) :=
    inferInstanceAs (T2Space (∀ a : A, Fin (d (t a)) → Fin (d (s a)) → ℂ))
  have hc := isClosed_exists_mem_compact_eq
    (Metric.sphere (0 : VertexMap d ℂ) 1) (isCompact_sphere (0 : VertexMap d ℂ) 1)
    (fun p : (Family s t d ℂ × Family s t d ℂ) × VertexMap d ℂ =>
      commutation s t d p.1.1 p.1.2 p.2)
    (continuous_commutation s t d) (0 : Family s t d ℂ)
  simpa only [unitIntertwinerLocus, Metric.mem_sphere, dist_zero_right] using hc

/-- On one fixed stable locus, unit intertwiners describe precisely the existing
product-GL orbit relation. A nonzero dimension vector is needed for normalization. -/
theorem orbitRel_iff_unitIntertwiner (θ : V → ℤ) (hd : ∃ v, d v ≠ 0)
    (M N : StableFamily s t d θ) :
    orbitRel s t d θ M N ↔ (M.val, N.val) ∈ unitIntertwinerLocus s t d := by
  constructor
  · rintro ⟨g, hg⟩
    let f : VertexMap d ℂ := fun v => (g v).val
    have hn : f ≠ 0 := gauge_vertexMap_nonzero d hd g
    have hf : commutation s t d M.val N.val f = 0 := by
      rw [← hg]
      exact gauge_commutes s t d g M.val
    refine ⟨((‖f‖ : ℂ)⁻¹) • f, norm_smul_inv_norm hn, ?_⟩
    rw [commutation_smul, hf, smul_zero]
  · rintro ⟨f, hn, hf⟩
    have hne : f ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hn
      exact zero_ne_one hn
    let φ := morphismOfCommutation s t d M.val N.val f hf
    have hφ : φ.map ≠ 0 := morphismOfCommutation_nonzero s t d M.val N.val f hf hne
    exact (complex_orbit_iff_iso s t d M.val N.val).mpr
      ⟨KroneckerFiniteQuiverHom.stableIso M.property N.property φ hφ⟩

/-- The exact orbit relation of `StableFamily` is closed, including the zero
dimension vector. Neither acyclicity nor a positive Euler form is assumed. -/
theorem isClosed_orbitRel (θ : V → ℤ) :
    IsClosed {p : StableFamily s t d θ × StableFamily s t d θ |
      orbitRel s t d θ p.1 p.2} := by
  classical
  by_cases hd : ∀ v, d v = 0
  · have horbit : ∀ M N : StableFamily s t d θ, orbitRel s t d θ M N := by
      intro M N
      refine ⟨1, ?_⟩
      rw [gauge_one]
      funext a i j
      have hi : i.val < 0 := by simpa [hd] using i.isLt
      exact False.elim (Nat.not_lt_zero _ hi)
    have heq : {p : StableFamily s t d θ × StableFamily s t d θ |
        orbitRel s t d θ p.1 p.2} = Set.univ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact horbit p.1 p.2
    rw [heq]
    exact isClosed_univ
  · have hn : ∃ v, d v ≠ 0 := by simpa only [not_forall] using hd
    have hp : Continuous (fun p : StableFamily s t d θ × StableFamily s t d θ =>
        (p.1.val, p.2.val)) :=
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))
    have hc := (isClosed_unitIntertwinerLocus s t d).preimage hp
    convert hc using 1
    ext p
    exact orbitRel_iff_unitIntertwiner s t d θ hn p.1 p.2

end KingDimcaExperiment

#print axioms KingDimcaExperiment.isClosed_unitIntertwinerLocus
#print axioms KingDimcaExperiment.orbitRel_iff_unitIntertwiner
#print axioms KingDimcaExperiment.isClosed_orbitRel
