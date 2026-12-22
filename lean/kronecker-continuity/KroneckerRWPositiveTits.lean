import KroneckerRWEulerReduction
import KroneckerRWOutsideRoots

/-! An unconditional instance including the real roots. When the base
Tits form is positive, every projected bipartite Tits form is positive. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerPublishedModuli KroneckerCanonicalKroneckerModuli
open KroneckerFiniteEnumerationSourceSplit KroneckerCanonicalStableOrbit
attribute [local instance] Classical.decEq Classical.propDecidable

def PositiveTits (D : Datum) : Prop :=
  (∑ e, D.dimension (D.source e) * D.dimension (D.target e)) <
    ∑ v, D.dimension v * D.dimension v

theorem fixed_of_positive (D : Datum) (w : D.A → ℤ) (h : PositiveTits D) :
    EulerFixed D w := by
  let : Subsingleton (canonical D) :=
    KroneckerStableOrbitEuler.stableOrbit_subsingleton D.source D.target D.dimension D.weight h
  let e : ↥(fixed D w) ≃ₜ ↥(canonical D) := {
    toFun := Subtype.val
    invFun := fun x => ⟨x,fun _ => Subsingleton.elim _ _⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_subtypeVal
    continuous_invFun := continuous_id.subtype_mk _ }
  exact HasEuler.transfer e (canonical_hasEuler D)

variable {m a b : ℕ}

theorem bi_positive (hm : 0 < m) (P : OrderedPartition m a) (Q : OrderedPartition m b)
    (ht : 0 < (b : ℤ)^2 + (a : ℤ)^2 - (m : ℤ)*b*a) :
    PositiveTits (bipartiteDatum P Q) := by
  have h : (a : ℤ) * b < (squareSum P : ℤ) + squareSum Q := by
    by_contra! he
    have hx := mul_le_mul_of_nonneg_left he (Int.natCast_nonneg m)
    nlinarith only [ht,hx,(variance P hm).1,(variance Q hm).1]
  unfold PositiveTits
  change (∑ e : Fin m × Fin m, _ ) < ∑ v : Fin m ⊕ Fin m, _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑ i, ∑ j, (Q.val j).val * (P.val i).val) < squareSum P + squareSum Q
  simp only [← Finset.sum_mul,Q.property,← Finset.mul_sum,P.property]
  rw [Nat.mul_comm b a]
  exact_mod_cast h

theorem rw_positive_tits (G : KroneckerScopedModuli.Geometry) (m a b : ℕ)
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < (b : ℤ)^2 + (a : ℤ)^2 - (m : ℤ)*b*a) :
    bipartiteSum m a b = (m : ℤ) * G.euler (KroneckerAllMPublishedDatum.datum m b a) := by
  let : NeZero m := ⟨hm.ne'⟩
  apply rw_of_two_actions G m a b ha hb
  · apply fixed_of_positive
    have h : m * (b*a) < b*b + a*a := by
      have he : (m : ℤ) * (b*a) < (b : ℤ)*b + (a : ℤ)*a := by nlinarith
      exact_mod_cast he
    change (∑ _ : Fin m, dimension b a 0 * dimension b a 1) <
      ∑ v, dimension b a v * dimension b a v
    simpa [Fin.sum_univ_two,dimension] using h
  · intro P Q
    apply fixed_of_positive
    rw [bi_base]
    exact bi_positive hm P Q ht

end TorusLocalization
