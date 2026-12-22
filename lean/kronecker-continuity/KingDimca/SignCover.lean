import SectionCollision
import GluedStackProduct

/-!
# Covers by sign conditions

This module supports the finite homology argument for the orbit spaces in §2.1.
-/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti MvPolynomial

variable {n m : ℕ}

/-- The data used by the product construction. The label can encode
all sign tests at once. The sections need only be weakly ordered on
a chart, and labels are transported on the active part of each chart. -/
structure SignCover {α : Type} (H : Set (Fin n → ℝ)) (label : (Fin n → ℝ) → ℝ → α) where
  idx : Type
  fin : Finite idx
  A : idx → Set (Fin n → ℝ)
  D : idx → Set (Fin n → ℝ)
  sa : ∀ i, IsSemialgebraic (A i)
  sd : ∀ i, IsSemialgebraic (D i)
  closed : ∀ i, IsClosed (D i)
  sub : ∀ i, A i ⊆ D i
  active : ∀ x ∈ H, ∃ i, x ∈ A i
  count : idx → ℕ
  root : ∀ i, Fin (count i) → D i → ℝ
  cont : ∀ i l, Continuous (root i l)
  mono : ∀ i x, Monotone fun l => root i l x
  agree : ∀ i j x (hi : x ∈ D i) (hj : x ∈ D j),
    (range fun l => root i l ⟨x, hi⟩) = range fun l => root j l ⟨x, hj⟩
  collision : ∀ i l m, IsSemialgebraic (Subtype.val '' {x : D i | root i l x = root i m x})
  carry : ∀ i (x y : D i), x.val ∈ A i → y.val ∈ A i →
    ∀ f : ℝ ≃o ℝ, (∀ l, f (root i l x) = root i l y) →
      ∀ t, label x.val t = label y.val (f t)

def signLabel (P : Fin m → MvPolynomial (Fin (n + 1)) ℝ) (x : Fin n → ℝ) (t : ℝ) :
    Fin m → SignType :=
  fun i => SignType.sign (eval (Fin.cons t x) (P i))

/-- A single delineation transports the full vector of signs, independently
of the Boolean predicate used to select a union of cells. -/
theorem carry_signs (P : Fin m → MvPolynomial (Fin (n + 1)) ℝ) (r : ℕ)
    {B : Set (Fin n → ℝ)}
    (L : Delineation (fun (q : verticalFamily P r) (x : B) => specializeVertical q.val x.val))
    (st : IsSemialgebraicStack B L.root) (x y : B) (f : ℝ ≃o ℝ)
    (hf : ∀ l, f (L.root l x) = L.root l y) (t : ℝ) :
    signLabel P x.val t = signLabel P y.val (f t) := by
  classical
  let Φ := fun a : Fin m → SignType => signLabel P x.val t = a
  let S := {z | Φ fun i => SignType.sign (eval z (P i))}
  have adapted (A) (ha : A ∈ stackCells B L.root) : A ⊆ S ∨ Disjoint A S := by
    refine subset_or_disjoint_setOf_sign (f := fun i z => eval z (P i)) ?_ Φ
    intro i
    have h : finSuccEquiv ℝ n (P i) ∈ verticalFamily P r := by
      unfold verticalFamily
      exact Finset.mem_image.mpr ⟨(i, 0), Finset.mem_univ _, rfl⟩
    simpa only [eval₂_id] using L.signInvariant_eval₂_of_mem_stackCells h ha
  obtain ⟨I, J, eq⟩ := selection_of_adapted st adapted
  have ht : (x, t) ∈ cylinder B ⁻¹' S := rfl
  rw [eq, selectedStack_transport I J (x := x) (y := y) f hf t, ← eq] at ht
  exact ht

/-- Close the restricted base cells. The exact marks theorem identifies
the extended values on overlaps, without identifying the lists of indices. -/
theorem regular_sign_cover (P : Fin m → MvPolynomial (Fin (n + 1)) ℝ) (r : ℕ)
    {H : Set (Fin n → ℝ)} (hs : IsSemialgebraic H) (hc : IsClosed H)
    (reg : RegularVertical (verticalFamily P r) H) :
    Nonempty (SignCover H (signLabel P)) := by
  classical
  obtain ⟨E, hd, he⟩ := sign_derivative_cad (S := univ) P (fun _ => True) rfl r
  have existsL (i : E) : ∃ L : Delineation
      (fun (q : verticalFamily P r) (x : i.val) => specializeVertical q.val x.val),
      IsSemialgebraicStack i.val L.root := by
    obtain ⟨L, st, _⟩ := he i.val i.property
    exact ⟨L, st⟩
  choose L st using existsL
  choose g hg mg eq using fun i => extend_regular_stack reg hc (L i)
  refine ⟨{ idx := E
            fin := hd.finite.to_subtype
            A := fun i => i.val ∩ H
            D := fun i => closure (i.val ∩ H)
            sa := fun i => (hd.isSemialgebraic i.property).inter hs
            sd := fun i => ((hd.isSemialgebraic i.property).inter hs).closure
            closed := fun _ => isClosed_closure
            sub := fun _ => subset_closure
            active := ?_
            count := fun i => (L i).count
            root := fun i l x => g i l x
            cont := fun i l => (g i l).continuous
            mono := mg
            agree := fun i j x hi hj => (eq i ⟨x, hi⟩).trans (eq j ⟨x, hj⟩).symm
            collision := fun i => collision_semi _ (extended_graph_semi (st i) hs (g i) (hg i))
            carry := ?_ }⟩
  · intro x hx
    obtain ⟨B, hb, h⟩ := mem_sUnion.mp (hd.isPartition.sUnion_eq_univ ▸ mem_univ x)
    exact ⟨⟨B, hb⟩, h, hx⟩
  · intro i x y hx hy f hf t
    refine carry_signs P r (L i) (st i) ⟨x.val, hx.1⟩ ⟨y.val, hy.1⟩ f ?_ t
    intro l
    rw [← hg i l x hx.1, ← hg i l y hy.1]
    exact hf l

def upperRegion (n : ℕ) (b : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | b ≤ x (Fin.last n)}

theorem upperRegion_semi (n : ℕ) (b : ℝ) : IsSemialgebraic (upperRegion n b) := by
  simpa [upperRegion] using
    (isSemialgebraic_eval_le (C b) (X (Fin.last n) : MvPolynomial (Fin (n + 1)) ℝ))

theorem upperRegion_closed (n : ℕ) (b : ℝ) : IsClosed (upperRegion n b) :=
  isClosed_le continuous_const (continuous_apply _)

/-- Every finite list of sign polynomials admits one parameter-preserving
chart with a finite marked cover on an entire closed ray. -/
theorem spatial_sign_cover (P : Fin m → MvPolynomial (Fin (n + 1 + 1)) ℝ) :
    ∃ (v : Fin (n + 1) → ℝ) (b : ℝ), v 0 ≠ 0 ∧
      Nonempty (SignCover (upperRegion n b)
        (signLabel (fun i => chartPolynomial v (withParameter (P i))))) := by
  obtain ⟨v, b, hv, h⟩ := chart_family_degree (fun i => withParameter (P i))
  let Q := fun i => chartPolynomial v (withParameter (P i))
  obtain ⟨r, hr⟩ := vertical_family_step Q
  exact ⟨v, b, hv, regular_sign_cover Q r (upperRegion_semi n b) (upperRegion_closed n b)
    ⟨hr, fun q => h r q.val q.property⟩⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.signLabel
#print axioms KingDimcaExperiment.carry_signs
#print axioms KingDimcaExperiment.regular_sign_cover
#print axioms KingDimcaExperiment.upperRegion
#print axioms KingDimcaExperiment.upperRegion_semi
#print axioms KingDimcaExperiment.upperRegion_closed
#print axioms KingDimcaExperiment.spatial_sign_cover
