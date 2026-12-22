import KroneckerReinekeExpansionArrows

/-! The projected source spaces and the intersections on the target
side bound the size of an arbitrary invariant pair. -/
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
def X (U : Submodule ℂ (S D)) (v : D.V) : Submodule ℂ (Vect D v) :=
  ⨆ i, U.map (proj D v i)
def Y (W : Submodule ℂ (T D)) (v : D.V) : Submodule ℂ (Vect D v) :=
  ⨅ j, W.comap (incl D v j)
def xdim (U : Submodule ℂ (S D)) (v : D.V) := finrank ℂ (X D U v)
def ydim (W : Submodule ℂ (T D)) (v : D.V) := finrank ℂ (Y D W v)

variable (M : Fam D) (U : Submodule ℂ (S D)) (W : Submodule ℂ (T D))
    (hi : PairInvariant (arrows D M) U W)

theorem upper : finrank ℂ U ≤ amount D (left D) (xdim D U) := by
  refine (source_bound (L D) U).trans ?_
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro v _
  have h (i : Fin (left D v)) :
      finrank ℂ (sourceParts (L D) U ⟨v,i⟩) ≤ xdim D U v :=
    Submodule.finrank_mono (show U.map (proj D v i) ≤ X D U v from
      le_iSup (fun k => U.map (proj D v k)) i)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

theorem lower : amount D (right D) (ydim D W) ≤ finrank ℂ W := by
  refine le_trans ?_ (sink_bound (R D) W)
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro v _
  have h (j : Fin (right D v)) :
      ydim D W v ≤ finrank ℂ (sinkParts (R D) W ⟨v,j⟩) :=
    Submodule.finrank_mono (show Y D W v ≤ W.comap (incl D v j) from
      iInf_le (fun k => W.comap (incl D v k)) j)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j))

theorem x_le : xdim D U ≤ D.dimension := by
  intro v
  simpa [Vect,Space,xdim] using (X D U v).finrank_le

include hi
theorem inside (v : D.V) : X D U v ≤ Y D W v := by
  apply iSup_le
  intro i
  apply le_iInf
  intro j
  rintro _ ⟨z,hz,rfl⟩
  have h := hi (label D (.inl ⟨v,i,j⟩)) z hz
  rw [apply_pack] at h
  exact h

theorem along_edge (a : D.A) :
    X D U (D.source a) ≤ (Y D W (D.target a)).comap (arrow D M a) := by
  apply iSup_le
  intro i
  unfold Y
  rw [Submodule.comap_iInf]
  apply le_iInf
  intro j
  rintro _ ⟨z,hz,rfl⟩
  have h := hi (label D (.inr ⟨a,i,j⟩)) z hz
  rw [apply_pack] at h
  exact h

def subobject (hi : PairInvariant (arrows D M) U W)
    (eq : xdim D U = ydim D W) : Subrep (rep D M) where
  space := X D U
  invariant := by
    intro a z hz
    have he : X D U (D.target a) = Y D W (D.target a) :=
      Submodule.eq_of_le_of_finrank_eq (inside D M U W hi _) (congrFun eq _)
    rw [he]
    exact along_edge D M U W hi a hz

end Reineke.Expansion
