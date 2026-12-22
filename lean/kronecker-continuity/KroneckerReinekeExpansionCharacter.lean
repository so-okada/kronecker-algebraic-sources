import KroneckerReinekeExpansionArrows
import KroneckerReinekeBipartiteCharacter
/-! The Kronecker character restricts to a positive power of King's
character. Both multiplicities include the same margin. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Expansion
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
open Reineke.Bipartite
attribute [local instance] Classical.decEq

open KroneckerPublishedIndivisibility
variable (D : Datum) (M : Fam D) (g : GroupAt D)

def vertexChange (v : D.V) : Vect D v ≃ₗ[ℂ] Vect D v := gaugeLinearEquiv D.dimension g v
def onCopies (c : D.V → ℕ) (i : Copies D c) :
    Space (dims D c i) ≃ₗ[ℂ] Space (dims D c i) := vertexChange D g i.1
def src := blocksEquiv (L D) (onCopies D g (left D))
def dst := blocksEquiv (R D) (onCopies D g (right D))

theorem proj_src (v : D.V) (i : Fin (left D v)) (x : S D) :
    proj D v i (src D g x) = vertexChange D g v (proj D v i x) :=
  cut_blocks (L D) (onCopies D g (left D)) x ⟨v,i⟩

theorem dst_incl (v : D.V) (j : Fin (right D v)) (x : Vect D v) :
    dst D g (incl D v j x) = incl D v j (vertexChange D g v x) :=
  blocks_put (R D) (onCopies D g (right D)) ⟨v,j⟩ x

def packedIso : KroneckerFiniteQuiverHom.Iso (rep (target D) (pack D M))
    (rep (target D) (pack D (act D g M))) where
  map v := Fin.cases (motive := fun v =>
    Space ((target D).dimension v) ≃ₗ[ℂ] Space ((target D).dimension v))
    (src D g) (fun _ => dst D g) v
  commutes := by
    intro l x
    change dst D g (arrows D M l x) = arrows D (act D g M) l (src D g x)
    obtain ⟨e,rfl⟩ := (label D).surjective l
    rw [apply_pack,apply_pack]
    rcases e with ⟨v,i,j⟩ | ⟨a,i,j⟩
    · simp only [block,LinearMap.comp_apply,dst_incl,proj_src]
    · simp only [block,LinearMap.comp_apply,dst_incl,proj_src]
      exact congrArg (incl D (D.target a) j)
        ((gaugeIso D.source D.target D.dimension g M).commutes a (proj D (D.source a) i x))

def packedGauge : GroupAt (target D) :=
  isoGauge _ _ _ (packedIso D M g)

theorem covariance : act (target D) (packedGauge D M g) (pack D M) = pack D (act D g M) :=
  isoGauge_action _ _ _ (packedIso D M g)

theorem det_copies (c : D.V → ℕ) :
    Matrix.det (LinearMap.toMatrix' (blocksEquiv (dims D c) (onCopies D g c)).toLinearMap) =
      (↑(∏ v, du D g v ^ c v) : ℂ) := by
  rw [LinearMap.det_toMatrix',det_blocks,Fintype.prod_sigma,Units.coe_prod]
  apply Finset.prod_congr rfl
  intro v _
  change (∏ _ : Fin (c v), LinearMap.det (Matrix.toLin' (g v).val)) = _
  rw [Matrix.toLin'_apply',Matrix.det_mulVecLin,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Units.val_pow_eq_pow_val]
  rfl

theorem det_src : du (target D) (packedGauge D M g) (0 : Fin 2) =
    ∏ v, du D g v ^ left D v := by
  apply Units.ext
  exact det_copies D g (left D)

theorem det_dst : du (target D) (packedGauge D M g) (1 : Fin 2) =
    ∏ v, du D g v ^ right D v := by
  apply Units.ext
  exact det_copies D g (right D)

theorem character_eq (hb : Balanced D) :
    chi (target D) (packedGauge D M g) = (chi D g) ^ total (L D) := by
  change (∏ v : Fin 2, du (target D) (packedGauge D M g) v ^ kingWeight (target D) v) =
    (∏ v, du D g v ^ kingWeight D v) ^ total (L D)
  rw [Fin.prod_univ_two,det_src,det_dst]
  rw [show kingWeight (target D) (0 : Fin 2) = -(total (R D):ℤ) from rfl,
    show kingWeight (target D) (1 : Fin 2) = (total (L D):ℤ) from KroneckerAllMPublishedDatum.king_character_one _ _ _]
  rw [← square D hb,zpow_neg,zpow_natCast,zpow_natCast,← inv_pow,← mul_pow]
  congr 1
  rw [← Finset.prod_inv_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  rw [kingWeight,← diff D v,zpow_neg,zpow_sub,zpow_natCast,zpow_natCast]
  simp [mul_comm]

end Reineke.Expansion
