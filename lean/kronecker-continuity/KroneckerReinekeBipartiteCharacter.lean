import KroneckerReinekeBipartitePack
import KroneckerReinekeBipartiteDet

/-! The product of vertex determinants gives the determinant of the
packed change of basis at each end. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Bipartite
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
variable {m : ℕ}
open KroneckerReflectionPairModel
variable {s t : Dim m}

open KroneckerKingCharacter KroneckerPublishedIndivisibility

variable (M : Fam (data s t)) (g : GroupAt (data s t))

def src (i : Fin m) : Space (s i) ≃ₗ[ℂ] Space (s i) :=
  gaugeLinearEquiv (data s t).dimension g (Sum.inr i)
def dst (j : Fin m) : Space (t j) ≃ₗ[ℂ] Space (t j) :=
  gaugeLinearEquiv (data s t).dimension g (Sum.inl j)

def packedIso : KroneckerFiniteQuiverHom.Iso (rep (K s t) (pack M))
    (rep (K s t) (pack (act (data s t) g M))) where
  map v := Fin.cases (motive := fun v =>
    Space ((K s t).dimension v) ≃ₗ[ℂ] Space ((K s t).dimension v))
    (blocksEquiv s (src g)) (fun _ => blocksEquiv t (dst g)) v
  commutes := by
    intro l x
    change blocksEquiv t (dst g) (arrows M l x) =
      arrows (act (data s t) g M) l (blocksEquiv s (src g) x)
    obtain ⟨⟨i,j⟩,rfl⟩ := (label m).surjective l
    rw [apply_pack,apply_pack,blocks_put,cut_blocks]
    exact congrArg (put t j)
      ((gaugeIso (data s t).source (data s t).target (data s t).dimension g M).commutes
        (j,i) (cut s i x))

def packedGauge : GroupAt (K s t) :=
  isoGauge _ _ _ (packedIso M g)

theorem covariance : act (K s t) (packedGauge M g) (pack M) = pack (act (data s t) g M) :=
  isoGauge_action _ _ _ (packedIso M g)

abbrev du (D : Datum) (u : GroupAt D) := determinantUnit D.dimension ℂ u

theorem det_src : du (K s t) (packedGauge M g) (0 : Fin 2) =
    ∏ i : Fin m, du (data s t) g (Sum.inr i) := by
  apply Units.ext
  rw [Units.coe_prod]
  change Matrix.det (LinearMap.toMatrix' (blocksEquiv s (src g)).toLinearMap) = _
  rw [LinearMap.det_toMatrix',det_blocks]
  apply Finset.prod_congr rfl
  intro i _
  exact Matrix.det_mulVecLin (g (Sum.inr i)).val

theorem det_dst : du (K s t) (packedGauge M g) (1 : Fin 2) =
    ∏ j : Fin m, du (data s t) g (Sum.inl j) := by
  apply Units.ext
  rw [Units.coe_prod]
  change Matrix.det (LinearMap.toMatrix' (blocksEquiv t (dst g)).toLinearMap) = _
  rw [LinearMap.det_toMatrix',det_blocks]
  apply Finset.prod_congr rfl
  intro j _
  exact Matrix.det_mulVecLin (g (Sum.inl j)).val

abbrev chi (D : Datum) := KroneckerKingCharacter.character D.dimension (kingWeight D) ℂ

theorem character_eq : chi (K s t) (packedGauge M g) = chi (data s t) g := by
  change (∏ v : Fin 2, du (K s t) (packedGauge M g) v ^ kingWeight (K s t) v) =
    ∏ v : Fin m ⊕ Fin m, du (data s t) g v ^ kingWeight (data s t) v
  rw [Fin.prod_univ_two,det_src,det_dst,Fintype.prod_sum_type,mul_comm]
  have hs (i : Fin m) : kingWeight (data s t) (Sum.inr i) = -(total t : ℤ) := rfl
  have ht (j : Fin m) : kingWeight (data s t) (Sum.inl j) = (total s : ℤ) :=
    neg_neg _
  simp only [hs,ht,KroneckerAllMPublishedDatum.king_character_zero,
    KroneckerAllMPublishedDatum.king_character_one,K,Finset.prod_zpow]
end Reineke.Bipartite
