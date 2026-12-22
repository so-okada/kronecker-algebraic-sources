import KroneckerBLMMRFlagOpen
import KroneckerBLMMRFlagNonsplit

/-!
# The common open part in the two chamber quotients

The closed and open embeddings here are canonical. To build a tube
one needs a neighbourhood of the closed part, a homotopy equivalence
with that part, and a product description of the punctured neighbourhood.
The homeomorphism on the outside is supplied by the quotient map.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags
open Topology
open scoped ContinuousMap

variable {m : ℕ} {R L S T : Finset Label} {w : Label → ℚ} {c : ℚ}
    {X Y D : Set (Blocks m R R)}

def ClosedPiece (X Y : Set (Blocks m R R)) : Prop :=
  IsOpenEmbedding (orbitInclusion (Set.inter_subset_left : X ∩ Y ⊆ X)) ∧
  IsClosedEmbedding (orbitInclusion ((fun _ hz => hz.1) : X \ Y ⊆ X)) ∧
  Set.range (orbitInclusion ((fun _ hz => hz.1) : X \ Y ⊆ X)) =
    (Set.range (orbitInclusion (Set.inter_subset_left : X ∩ Y ⊆ X)))ᶜ

theorem wall_closed_pieces (m : ℕ) (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (hr : rate T < rate S) :
    ClosedPiece (side m w c (S ∪ T) S) (side m w c (S ∪ T) T) ∧
    ClosedPiece (side m w c (S ∪ T) T) (side m w c (S ∪ T) S) := by
  obtain ⟨hx,hy⟩ := open_sides m hw hg ht hr
  have hu := saturated_side m w c (S ∪ T) S
  have hv := saturated_side m w c (S ∪ T) T
  exact ⟨wall_orbit_pieces hu hv (hy.preimage continuous_subtypeVal),
    wall_orbit_pieces hv hu (hx.preimage continuous_subtypeVal)⟩

def Neighbourhood (X D : Set (Blocks m R R)) : Prop :=
  ∃ (hd : D ⊆ X) (U : Set (orbit X)) (n : ℕ), IsOpen U ∧
    Set.range (orbitInclusion ((fun _ hz => hz.1) : X \ D ⊆ X)) ⊆ U ∧
    Nonempty (U ≃ₕ orbit (X \ D)) ∧
    LocalProduct (orbit (X \ D)) (U ∩ Set.range (orbitInclusion hd) : Set (orbit X))
      ({x : Fin n → ℂ | x ≠ 0} : Set (Fin n → ℂ))

theorem Neighbourhood.tube (h : Neighbourhood X D) (hx : Saturated X)
    (hd : Saturated D) (ho : IsOpen D) :
    Nonempty (ComplexTube (orbit X) (orbit (X \ D)) (orbit D)) := by
  obtain ⟨hsub,U,n,hu,hc,⟨r⟩,p⟩ := h
  exact ⟨tube_of_open_orbit hsub hd hx (ho.preimage continuous_subtypeVal) U hu hc r n p⟩

theorem wall_tubes (hw : Decreasing L w) (hg : Generic L w)
    (ht : Tied L w c S T) (hr : rate T < rate S)
    (X Y : Set (Blocks m (S ∪ T) (S ∪ T)))
    (hx : X = side m w c (S ∪ T) S) (hy : Y = side m w c (S ∪ T) T)
    (ha : Neighbourhood X (X ∩ Y)) (hb : Neighbourhood Y (X ∩ Y)) :
    Nonempty (ComplexTube (orbit X) (orbit (nonsplit m w c (S ∪ T) T)) (orbit (X ∩ Y))) ∧
    Nonempty (ComplexTube (orbit Y) (orbit (nonsplit m w c (S ∪ T) S)) (orbit (X ∩ Y))) := by
  have h₁ : X \ (X ∩ Y) = nonsplit m w c (S ∪ T) T := by
    rw [show X \ (X ∩ Y) = X \ Y by ext z; simp only [Set.mem_sdiff,Set.mem_inter_iff]; tauto,
      hx,hy,changed_eq_nonsplit m hw hg ht]
  have h₂ : Y \ (X ∩ Y) = nonsplit m w c (S ∪ T) S := by
    rw [show Y \ (X ∩ Y) = Y \ X by ext z; simp only [Set.mem_sdiff,Set.mem_inter_iff]; tauto,
      hx,hy,opposite_eq_nonsplit m hw hg ht]
  have hu : Saturated X := by rw [hx]; exact saturated_side _ _ _ _ _
  have hv : Saturated Y := by rw [hy]; exact saturated_side _ _ _ _ _
  have ho : IsOpen (X ∩ Y) := by
    rw [hx,hy]
    obtain ⟨e,f⟩ := open_sides m hw hg ht hr
    exact e.inter f
  rw [← h₁,← h₂]
  exact ⟨ha.tube hu (hu.inter hv) ho,hb.tube hv (hu.inter hv) ho⟩

end BLMMRPrimitive.Flags
end
