import MarkedCAD

/-! Section 2.1. Apply `MarkedCAD` to polynomials and their derivatives to
control the signs used for extending sections. The decomposition comes from Tau Ceti. -/

noncomputable section
set_option autoImplicit false
namespace KingDimcaExperiment
open Set TauCeti MvPolynomial

variable {n m : ℕ} {S : Set (Fin (n + 1) → ℝ)}

/-- Recover the index sets used by the gluing theorem from a CAD
adapted to the target set. -/
theorem selection_of_adapted {C : Set (Fin n → ℝ)} {k : ℕ} {v : Fin k → C → ℝ}
    (st : IsSemialgebraicStack C v)
    (adapted : ∀ A ∈ stackCells C v, A ⊆ S ∨ Disjoint A S) :
    ∃ I J, cylinder C ⁻¹' S = selectedStack v I J := by
  let I := {i | cylinder C '' sectionSet v i ⊆ S}
  let J := {j | cylinder C '' sectorSet v j ⊆ S}
  refine ⟨I, J, ?_⟩
  ext z
  constructor
  · intro hz
    have part : z ∈ (⋃ i, sectionSet v i) ∪ ⋃ j, sectorSet v j := by
      rw [iUnion_sectionSet_union_iUnion_sectorSet (θ := v) (fun x => (st.strictMono x).monotone)]
      exact mem_univ _
    rcases part with h | h
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact Or.inl ⟨i, (adapted _ (image_cylinder_sectionSet_mem_stackCells i)).resolve_right
        (fun d => disjoint_left.mp d (mem_image_of_mem _ hi) hz), hi⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact Or.inr ⟨j, (adapted _ (image_cylinder_sectorSet_mem_stackCells j)).resolve_right
        (fun d => disjoint_left.mp d (mem_image_of_mem _ hj) hz), hj⟩
  · rintro (⟨i, hi, h⟩ | ⟨j, hj, h⟩)
    · exact (show cylinder C '' sectionSet v i ⊆ S from hi) (mem_image_of_mem _ h)
    · exact (show cylinder C '' sectorSet v j ⊆ S from hj) (mem_image_of_mem _ h)

/-- The original sign polynomials and their first r vertical derivatives,
viewed as univariate polynomials over the base coordinate ring. -/
def verticalFamily (P : Fin m → MvPolynomial (Fin (n + 1)) ℝ) (r : ℕ) :
    Finset (Polynomial (MvPolynomial (Fin n) ℝ)) := by
  classical
  exact Finset.univ.image fun a : Fin m × Fin (r + 1) =>
    (fun q : Polynomial (MvPolynomial (Fin n) ℝ) => Polynomial.derivative q)^[a.2.val]
      (finSuccEquiv ℝ n (P a.1))

def specializeVertical (q : Polynomial (MvPolynomial (Fin n) ℝ)) (x : Fin n → ℝ) :
    Polynomial ℝ := q.map (eval₂Hom (RingHom.id ℝ) x)

/-- Keep the prescribed polynomials when constructing derivative stacks. -/
theorem sign_derivative_cad (P : Fin m → MvPolynomial (Fin (n + 1)) ℝ)
    (Φ : (Fin m → SignType) → Prop)
    (hs : S = {x | Φ fun i => SignType.sign (eval x (P i))}) (r : ℕ) :
    ∃ D, IsCAD n D ∧ ∀ C ∈ D, ∃ L : Delineation
        (fun (q : verticalFamily P r) (x : C) => specializeVertical q.val x.val),
        IsSemialgebraicStack C L.root ∧ (∃ I J, cylinder C ⁻¹' S = selectedStack L.root I J) ∧
        ∀ x : C, range (fun i => L.root i x) =
          {t | ∃ q ∈ verticalFamily P r, specializeVertical q x.val ≠ 0 ∧
            (specializeVertical q x.val).IsRoot t} := by
  classical
  subst S
  let G := verticalFamily P r
  have base (i) : finSuccEquiv ℝ n (P i) ∈ G := by
    unfold G verticalFamily
    exact Finset.mem_image.mpr ⟨(i, 0), Finset.mem_univ _, rfl⟩
  obtain ⟨D, hd, proj⟩ := exists_isCAD_signInvariant G.collinsProjection
  refine ⟨D, hd, fun C hc => ?_⟩
  obtain ⟨L⟩ := nonempty_delineation_of_signInvariant_collinsProjection
    (F := G) (φ := RingHom.id ℝ) (hd.isConnected hc).isPreconnected fun q hq => by
      simpa only [eval₂_id] using proj q hq C hc
  have st := L.isSemialgebraicStack (hd.isSemialgebraic hc)
  refine ⟨L, st, selection_of_adapted st ?_, ?_⟩
  · intro A ha
    refine subset_or_disjoint_setOf_sign (f := fun i x => eval x (P i)) ?_ Φ
    intro i
    simpa only [eval₂_id] using L.signInvariant_eval₂_of_mem_stackCells (base i) ha
  · intro x
    rw [L.range_root x]
    ext t
    constructor
    · rintro ⟨q, hq, ht⟩
      exact ⟨q.val, q.property, hq, ht⟩
    · rintro ⟨q, hq, hn, ht⟩
      exact ⟨⟨q, hq⟩, hn, ht⟩

/-- One sign description works at every derivative depth. The CAD is
allowed to change with depth. Its sections are exactly the real roots
of the nonzero specializations, with no auxiliary sections. -/
theorem semialgebraic_derivative_cad (hs : IsSemialgebraic S) :
    ∃ m : ℕ, ∃ P : Fin m → MvPolynomial (Fin (n + 1)) ℝ,
      (∃ Φ : (Fin m → SignType) → Prop, S = {x | Φ fun i => SignType.sign (eval x (P i))}) ∧
      ∀ r : ℕ, ∃ D, IsCAD n D ∧ ∀ C ∈ D, ∃ L : Delineation
        (fun (q : verticalFamily P r) (x : C) => specializeVertical q.val x.val),
        IsSemialgebraicStack C L.root ∧ (∃ I J, cylinder C ⁻¹' S = selectedStack L.root I J) ∧
        ∀ x : C, range (fun i => L.root i x) =
          {t | ∃ q ∈ verticalFamily P r, specializeVertical q x.val ≠ 0 ∧
            (specializeVertical q x.val).IsRoot t} := by
  classical
  obtain ⟨l, P, Φ, he⟩ := hs.exists_eq_setOf_sign_eval
  exact ⟨l, P, ⟨Φ, he⟩, sign_derivative_cad P Φ he⟩

end KingDimcaExperiment

#print axioms KingDimcaExperiment.selection_of_adapted
#print axioms KingDimcaExperiment.verticalFamily
#print axioms KingDimcaExperiment.specializeVertical
#print axioms KingDimcaExperiment.semialgebraic_derivative_cad
#print axioms KingDimcaExperiment.sign_derivative_cad
