import KroneckerBLMMRFlagInduced
import KroneckerBLMMRFlagEmpty

/-!
# Quotients of loci in adapted coordinates

An isomorphism is a pair of invertible linear maps preserving every
flag step in both directions and intertwining all central arrows.
For a locus we use the subspace topology on its complex matrix tuples
and the quotient topology on the isomorphism classes.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open KroneckerOrdinarySingularEuler

variable {m : ℕ} {R : Finset Label}

def FilteredIso (A B : Blocks m R R) : Prop :=
  ∃ g : ∀ t, Fibre R t ≃ₗ[ℂ] Fibre R t,
    (∀ t i x, g t x ∈ stepSpace R t i ↔ x ∈ stepSpace R t i) ∧
    (∀ e x, g false (arrowMap A e x) = arrowMap B e (g true x))

def orbitRel (V : Set (Blocks m R R)) : Setoid V where
  r A B := FilteredIso A.val B.val
  iseqv := by
    constructor
    · intro A
      exact ⟨fun _ => LinearEquiv.refl ℂ _, fun _ _ _ => Iff.rfl, fun _ _ => rfl⟩
    · rintro A B ⟨g,hg,he⟩
      refine ⟨fun t => (g t).symm, ?_, ?_⟩
      · intro t i x
        simpa only [LinearEquiv.apply_symm_apply] using (hg t i ((g t).symm x)).symm
      · intro e x
        apply (g false).injective
        rw [LinearEquiv.apply_symm_apply, he, LinearEquiv.apply_symm_apply]
    · rintro A B C ⟨g,hg,he⟩ ⟨f,hf,hd⟩
      refine ⟨fun t => (g t).trans (f t), ?_, ?_⟩
      · exact fun t i x => (hf t i (g t x)).trans (hg t i x)
      · intro e x
        simp only [LinearEquiv.trans_apply, he, hd]

def orbit (V : Set (Blocks m R R)) : TopCat.{0} := TopCat.of (Quotient (orbitRel V))

/-- A total function on loci. A use for a moduli space requires an
admissibility proof for the quotient. -/
def orbitEuler (V : Set (Blocks m R R)) : ℤ := by
  classical
  exact if h : Admissible (orbit V) then ordinaryEuler (orbit V) h else 0

theorem orbitEuler_of_admissible {V : Set (Blocks m R R)} (h : Admissible (orbit V)) :
    orbitEuler V = ordinaryEuler (orbit V) h := by
  classical
  exact dite_eq_left h

theorem orbit_empty (m : ℕ) (R : Finset Label) :
    IsEmpty (orbit (∅ : Set (Blocks m R R))) := by
  change IsEmpty (Quotient (orbitRel (∅ : Set (Blocks m R R))))
  exact ⟨fun q => Quotient.inductionOn q (fun A => A.property)⟩

theorem orbitEuler_empty (m : ℕ) (R : Finset Label) :
    orbitEuler (∅ : Set (Blocks m R R)) = 0 := by
  let := orbit_empty m R
  rw [orbitEuler_of_admissible (empty_admissible _), euler_empty]

theorem orbit_singleton (m : ℕ) (h : R.card = 1) :
    Subsingleton (orbit (Set.univ : Set (Blocks m R R))) := by
  have hd : Subsingleton (Blocks m R R) := by
    constructor
    intro A B
    funext e i j
    have hi := (Finset.mem_filter.mp i.property)
    have hj := (Finset.mem_filter.mp j.property)
    obtain ⟨k,hk⟩ := Finset.card_eq_one.mp h
    have one (u : Label) (hu : u ∈ R) : u = k := by
      rw [hk, Finset.mem_singleton] at hu
      exact hu
    have hij : i.val = j.val := (one i.val hi.1).trans (one j.val hj.1).symm
    exact (Bool.false_ne_true (hj.2.symm.trans ((congrArg Prod.fst hij.symm).trans hi.2))).elim
  change Subsingleton (Quotient (orbitRel (Set.univ : Set (Blocks m R R))))
  constructor
  intro a b
  exact Quotient.inductionOn₂ a b (fun A B => congrArg (Quotient.mk _) (Subsingleton.elim A B))

theorem orbitEuler_singleton (m : ℕ) (h : R.card = 1) :
    orbitEuler (Set.univ : Set (Blocks m R R)) = 1 := by
  let V : Set (Blocks m R R) := Set.univ
  let : Nonempty (orbit V) := ⟨Quotient.mk (orbitRel V) ⟨0,Set.mem_univ _⟩⟩
  let : Subsingleton (orbit V) := orbit_singleton m h
  change orbitEuler V = 1
  rw [orbitEuler_of_admissible (singleton_admissible (orbit V)), ordinaryEuler_singleton]

end BLMMRPrimitive.Flags
end
