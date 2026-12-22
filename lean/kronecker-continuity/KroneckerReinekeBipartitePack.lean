import KroneckerReinekeBipartiteSum
import KroneckerReflectionPairStability

/-! One ordered pair of vertices per arrow, with one padded matrix for each pair. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace Reineke.Bipartite
open Module KroneckerPublishedModuli KroneckerFiniteQuiverHom KroneckerRingQuiverFamilies
variable {m : ℕ}
open KroneckerReflectionPairModel
variable {s t : Dim m}

def data (s t : Dim m) : Datum where
  V := Fin m ⊕ Fin m
  A := Fin m × Fin m
  vertices := inferInstance
  arrows := inferInstance
  source e := .inr e.2
  target e := .inl e.1
  dimension := Sum.elim t s
  weight := Sum.elim (fun _ => -(total s : ℤ)) (fun _ => (total t : ℤ))

abbrev K (s t : Dim m) := KroneckerAllMPublishedDatum.datum (m*m) (total s) (total t)
abbrev Fam (D : Datum) := Family D.source D.target D.dimension ℂ
abbrev rep (D : Datum) (M : Fam D) := toRepresentation D.source D.target D.dimension M
abbrev GroupAt (D : Datum) := Gauge D.dimension ℂ
abbrev act (D : Datum) := gauge D.source D.target D.dimension (R := ℂ)

theorem acyclic (s t : Dim m) : Acyclic (data s t) :=
  ⟨Sum.elim (fun _ => 1) (fun _ => 0),fun _ => Nat.zero_lt_one⟩

theorem balanced (s t : Dim m) : Balanced (data s t) := by
  change (∑ v : Fin m ⊕ Fin m, (data s t).weight v * ((data s t).dimension v : ℤ)) = 0
  rw [Fintype.sum_sum_type]
  rw [add_comm]
  change (∑ i, (total t : ℤ) * s i) + (∑ j, -(total s : ℤ) * t j) = 0
  simp only [← Finset.mul_sum,← Nat.cast_sum, total]
  ring

theorem dim_sum (s t : Dim m) :
    (∑ v, (data s t).dimension v) = total s + total t :=
  (Fintype.sum_sum_type (fun v : Fin m ⊕ Fin m => (data s t).dimension v)).trans (Nat.add_comm (total t) (total s))

theorem nonzero (h : 0 < total s + total t) : Nonzero (data s t) := by
  intro hz
  rw [← dim_sum,hz] at h
  simp at h

def label (m : ℕ) : (Fin m × Fin m) ≃ Fin (m*m) := finProdFinEquiv

def arrow (M : Fam (data s t)) (i j : Fin m) : Space (s i) →ₗ[ℂ] Space (t j) :=
  Matrix.toLin' (M (j,i))

def padded (M : Fam (data s t)) (e : Fin m × Fin m) :
    Space (total s) →ₗ[ℂ] Space (total t) :=
  (put t e.2).comp ((arrow M e.1 e.2).comp (cut s e.1))

def pack (M : Fam (data s t)) : Fam (K s t) :=
  fun l => LinearMap.toMatrix' (padded M ((label m).symm l))

def arrows (M : Fam (data s t)) : PairRep (m*m) (total s) (total t) :=
  fun l => Matrix.toLin' (pack M l)

theorem apply_pack (M : Fam (data s t)) (i j : Fin m) (x : Space (total s)) :
    arrows M (label m (i,j)) x = put t j (arrow M i j (cut s i x)) := by
  change Matrix.toLin' (LinearMap.toMatrix' (padded M ((label m).symm (label m (i,j))))) x = _
  simp only [Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix',Equiv.symm_apply_apply]
  rfl

variable (M : Fam (data s t)) (U : Submodule ℂ (Space (total s)))
    (W : Submodule ℂ (Space (total t)))

def splitSub (hi : PairInvariant (arrows M) U W) : Subrep (rep (data s t) M) where
  space v := Sum.rec (motive := fun v => Submodule ℂ (Space ((data s t).dimension v)))
    (sinkParts t W) (sourceParts s U) v
  invariant := by
    rintro ⟨j,i⟩ x hx
    change x ∈ sourceParts s U i at hx
    obtain ⟨z,hz,rfl⟩ := hx
    have he := hi (label m (i,j)) z hz
    rw [apply_pack] at he
    exact he

theorem split_size (hi : PairInvariant (arrows M) U W) :
    size (splitSub M U W hi) =
      (∑ i, finrank ℂ (sourceParts s U i)) + ∑ j, finrank ℂ (sinkParts t W j) := by
  rw [add_comm (∑ i, finrank ℂ (sourceParts s U i))]
  exact Fintype.sum_sum_type (fun v : Fin m ⊕ Fin m => finrank ℂ ((splitSub M U W hi).space v))

theorem split_weight (hi : PairInvariant (arrows M) U W) :
    weight (data s t).weight (splitSub M U W hi) =
      (total t : ℤ) * ↑(∑ i, finrank ℂ (sourceParts s U i)) -
      (total s : ℤ) * ↑(∑ j, finrank ℂ (sinkParts t W j)) := by
  refine (Fintype.sum_sum_type (fun v : Fin m ⊕ Fin m => (data s t).weight v * (finrank ℂ ((splitSub M U W hi).space v) : ℤ))).trans ?_
  rw [add_comm]
  simp only [Nat.cast_sum,Finset.mul_sum,sub_eq_add_neg,← Finset.sum_neg_distrib,← neg_mul]
  rfl
end Reineke.Bipartite
