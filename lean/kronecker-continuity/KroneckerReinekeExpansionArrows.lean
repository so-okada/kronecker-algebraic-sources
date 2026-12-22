import KroneckerReinekeExpansionWeights
/-! Encode each original arrow between every corresponding pair of copies.
Identity arrows compare the copies of a single vertex. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Expansion
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
open Reineke.Bipartite
attribute [local instance] Classical.decEq

open KroneckerReflectionPairModel
variable (D : Datum)

abbrev Links := Σ v : D.V, Fin (left D v) × Fin (right D v)
abbrev Edges := Σ a : D.A, Fin (left D (D.source a)) × Fin (right D (D.target a))
abbrev Labels := Links D ⊕ Edges D
def number := Fintype.card (Labels D)
def label : Labels D ≃ Fin (number D) := Fintype.equivFin _
abbrev target := KroneckerAllMPublishedDatum.datum (number D) (total (L D)) (total (R D))

abbrev Vect (v : D.V) := Space (D.dimension v)
abbrev S := Space (total (L D))
abbrev T := Space (total (R D))
def proj (v : D.V) (i : Fin (left D v)) : S D →ₗ[ℂ] Vect D v := cut (L D) ⟨v,i⟩
def incl (v : D.V) (j : Fin (right D v)) : Vect D v →ₗ[ℂ] T D := put (R D) ⟨v,j⟩
def arrow (M : Fam D) (a : D.A) : Vect D (D.source a) →ₗ[ℂ] Vect D (D.target a) :=
  Matrix.toLin' (M a)

def block (M : Fam D) : Labels D → (S D →ₗ[ℂ] T D)
  | .inl ⟨v,i,j⟩ => (incl D v j).comp (proj D v i)
  | .inr ⟨a,i,j⟩ => (incl D (D.target a) j).comp ((arrow D M a).comp (proj D (D.source a) i))

def pack (M : Fam D) : Fam (target D) :=
  fun l => LinearMap.toMatrix' (block D M ((label D).symm l))

def arrows (M : Fam D) : PairRep (number D) (total (L D)) (total (R D)) :=
  fun l => Matrix.toLin' (pack D M l)

theorem apply_pack (M : Fam D) (l : Labels D) (x : S D) :
    arrows D M (label D l) x = block D M l x := by
  change Matrix.toLin' (LinearMap.toMatrix' (block D M ((label D).symm (label D l)))) x = _
  simp only [Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix',Equiv.symm_apply_apply]

def first (v : D.V) : Fin (left D v) := ⟨0,left_pos D v⟩
def lastCopy (v : D.V) : Fin (right D v) := ⟨0,right_pos D v⟩
def liftAt (v : D.V) : Vect D v →ₗ[ℂ] S D := put (L D) ⟨v,first D v⟩
theorem proj_lift (v : D.V) (x : Vect D v) : proj D v (first D v) (liftAt D v x) = x :=
  cut_put (L D) ⟨v,first D v⟩ x
theorem incl_inj (v : D.V) (j : Fin (right D v)) : Function.Injective (incl D v j) :=
  put_inj (R D) ⟨v,j⟩

end Reineke.Expansion
