import ChartFamily
import DelineatedStack

/-!
# Closed charts

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti MvPolynomial

variable {n : ℕ} {B H : Set (Fin n → ℝ)}
    {G : Finset (Polynomial (MvPolynomial (Fin n) ℝ))}

/-- The two uniform properties needed on the closed base region. -/
def RegularVertical (G : Finset (Polynomial (MvPolynomial (Fin n) ℝ)))
    (H : Set (Fin n → ℝ)) : Prop :=
  (∀ q : G, (∀ x, Polynomial.derivative (specializeVertical q.val x) = 0) ∨
    ∃ p : G, ∀ x, Polynomial.derivative (specializeVertical q.val x) = specializeVertical p.val x) ∧
  ∀ q : G, (∀ x ∈ H, specializeVertical q.val x = 0) ∨
    ∃ d : ℕ, ∀ x ∈ H, specializeVertical q.val x ≠ 0 ∧
      (specializeVertical q.val x).natDegree = d

/-- The restricted part of a cell is dense in its own closure. -/
theorem dense_in_closed_cell {X : Type} [TopologicalSpace X] (A : Set X) :
    Dense ((Subtype.val : closure A → X) ⁻¹' A) := by
  apply Subtype.dense_iff.mpr
  apply closure_mono
  exact fun x hx => ⟨⟨x, subset_closure hx⟩, hx, rfl⟩

/-- Each section has a single carrying polynomial on the whole dense
stratum. Its positive multiplicity excludes the nullified alternative. -/
theorem regular_section_bound (reg : RegularVertical G H)
    {X : Type} [TopologicalSpace X] (π : X → Fin n → ℝ) (cπ : Continuous π)
    (into : ∀ x, π x ∈ H) {U : Set X} (hd : Dense U)
    (L : Delineation (fun (q : G) (x : U) => specializeVertical q.val (π x.val)))
    (l : Fin L.count) (f : X → ℝ) (hf : ∀ x : U, f x.val = L.root l x)
    (x : X) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      ∃ K : Set ℝ, IsCompact K ∧ MapsTo f (U ∩ W) K := by
  obtain ⟨q, hq⟩ := L.exists_multiplicity_pos l
  rcases reg.2 q with hz | ⟨d, h⟩
  · obtain ⟨y, _, hy⟩ := mem_closure_iff.mp (hd x) univ isOpen_univ (mem_univ _)
    exact False.elim (((L.multiplicity_pos_iff ⟨y, hy⟩).mp hq).1 (hz _ (into y)))
  refine vertical_degree_bound U f π cπ q.val (fun y => (h _ (into y)).1)
    (d := d) (fun y => (h _ (into y)).2) ?_ x
  intro y hy
  rw [show f y = L.root l ⟨y, hy⟩ from hf ⟨y, hy⟩]
  exact ((L.multiplicity_pos_iff ⟨y, hy⟩).mp hq).2

/-- Restrict a delineation to a closed region and continuously extend
all sections to the closure of the restriction, with exact frontier marks. -/
theorem extend_regular_stack (reg : RegularVertical G H) (hc : IsClosed H)
    (L : Delineation (fun (q : G) (x : B) => specializeVertical q.val x.val)) :
    ∃ g : Fin L.count → C(↥(closure (B ∩ H)), ℝ),
      (∀ i (x : closure (B ∩ H)) (h : x.val ∈ B), g i x = L.root i ⟨x.val, h⟩) ∧
      (∀ x, Monotone fun i => g i x) ∧
      ∀ x, (range fun i => g i x) =
        {t | ∃ q : G, specializeVertical q.val x.val ≠ 0 ∧
          (specializeVertical q.val x.val).eval t = 0} := by
  classical
  let D := closure (B ∩ H)
  let U := (Subtype.val : D → Fin n → ℝ) ⁻¹' (B ∩ H)
  have hd : Dense U := dense_in_closed_cell _
  have into (x : D) : x.val ∈ H := closure_minimal inter_subset_right hc x.property
  let b := fun x : U => (⟨x.val.val, x.property.1⟩ : B)
  have cb : Continuous b := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  let θ := fun i (x : D) => if h : x.val ∈ B then L.root i ⟨x.val, h⟩ else 0
  have ht (i) (x : U) : θ i x.val = L.root i (b x) := dite_eq_left x.property.1
  let P := fun (q : G) (x : D) => specializeVertical q.val x.val
  have cp (q : G) : Continuous (fun z : D × ℝ => (P q z.1).eval z.2) :=
    continuous_eval_pullback (specializeVertical q.val) Subtype.val continuous_subtypeVal
      (continuous_vertical_eval q.val)
  have step (q : G) : (∀ x, Polynomial.derivative (P q x) = 0) ∨
      ∃ p : G, ∀ x, Polynomial.derivative (P q x) = P p x :=
    (reg.1 q).imp (fun h x => h x.val) (fun ⟨p, h⟩ => ⟨p, fun x => h x.val⟩)
  have stable (q : G) (x : D) (h : P q x ≠ 0) (y : D) : P q y ≠ 0 := by
    rcases reg.2 q with z | ⟨_, nz⟩
    · exact False.elim (h (z _ (into x)))
    · exact (nz _ (into y)).1
  obtain ⟨g, hg, mg, eq, _⟩ := extend_delineated_stack hd P cp step stable
    (L.comp b cb) θ ht (fun i => regular_section_bound reg Subtype.val continuous_subtypeVal
      into hd (L.comp b cb) i (θ i) (ht i))
  refine ⟨g, ?_, mg, eq⟩
  intro i x h
  exact (hg i (show x ∈ U from ⟨h, into x⟩)).trans (dite_eq_left h)

end KingDimcaExperiment

#print axioms KingDimcaExperiment.RegularVertical
#print axioms KingDimcaExperiment.dense_in_closed_cell
#print axioms KingDimcaExperiment.regular_section_bound
#print axioms KingDimcaExperiment.extend_regular_stack
