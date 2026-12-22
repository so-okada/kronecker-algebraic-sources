import KroneckerRWGradedModuli
import KroneckerFiniteAccumulatedStableIndex

/-! A finite range of normalized characters follows from the radius bound
for actual stable representations. No primitivity hypothesis is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace TorusLocalization
open KroneckerAbelianCover LabeledWalk KroneckerFiniteSupportInducedQuiver
open KroneckerStableSupportRadiusBound KroneckerBoundedCoverDimensions
attribute [local instance] Classical.decEq Classical.propDecidable

variable (Q : TypedQuiver) [Fintype Q.A] (w : Q.A → ℤ)

def maxJump : ℕ := Finset.univ.sup fun e : Q.A => (w e).natAbs

theorem step_bound (e : Q.A) :
    -(maxJump Q w : ℤ) ≤ w e ∧ w e ≤ (maxJump Q w : ℤ) := by
  have h : (w e).natAbs ≤ maxJump Q w :=
    Finset.le_sup (f := fun a => (w a).natAbs) (Finset.mem_univ e)
  omega

theorem walk_bound {u v : (cover Q w).V}
    (p : LabeledWalk (cover Q w).source (cover Q w).target u v) :
    v.2 ≤ u.2 + ((labels p).length : ℤ) * (maxJump Q w : ℤ) := by
  induction p with
  | nil => simp [labels]
  | forward e p ih =>
    change _ ≤ e.2 + w e.1 + _ at ih
    simp only [labels, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [ih, (step_bound Q w e.1).2]
  | backward e p ih =>
    change _ ≤ e.2 + _ at ih
    simp only [labels, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [ih, (step_bound Q w e.1).1]

variable [Fintype Q.V] (θ : Q.V → ℤ) (δ : Q.V → ℕ)

theorem index_total (i : Index Q w θ δ) : i.val.sum (fun _ n => n) = ∑ v, δ v := by
  have he : (i.val.mapDomain Prod.fst).sum (fun _ n => n) = i.val.sum (fun _ n => n) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  rw [← he, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_congr rfl (fun v _ => i.property.2.1 v)

/-- With minimum degree zero the occupied degrees are in [0, dimension × maxJump]. -/
def degreeRange : Finset ℤ :=
  Finset.Icc 0 (((∑ v, δ v : ℕ) : ℤ) * (maxJump Q w : ℤ))

theorem degree_bound (i : Index Q w θ δ) (v : (cover Q w).V) (hv : v ∈ i.val.support) :
    v.2 ∈ degreeRange Q w δ := by
  obtain ⟨u,hu,hz⟩ := i.property.1.1
  obtain ⟨R,hR⟩ := (nonempty_iff Q w θ i.val).mp i.property.2.2
  obtain ⟨p,_,hp⟩ := stable_support_radius (cover Q w) i.val R (fun x => θ x.1) hR
    ⟨u,hu⟩ _ (index_total Q w θ δ i).le ⟨v,hv⟩
  refine Finset.mem_Icc.mpr ⟨i.property.1.2 v hv, ?_⟩
  have h := walk_bound Q w p
  change v.2 ≤ u.2 + _ at h
  rw [hz,zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (Int.natCast_nonneg _))

def encode (i : Index Q w θ δ) :
    Q.V × ↥(degreeRange Q w δ) → Fin ((∑ v, δ v) + 1) :=
  fun x => ⟨i.val (x.1,x.2.val), Nat.lt_succ_of_le
    ((coordinate_le_total i.val _).trans_eq (index_total Q w θ δ i))⟩

theorem encode_injective : Function.Injective (encode Q w θ δ) := by
  intro i j h
  apply Subtype.ext
  ext v
  by_cases hv : v.2 ∈ degreeRange Q w δ
  · exact congrArg Fin.val (congrFun h (v.1,⟨v.2,hv⟩))
  · exact (Finsupp.notMem_support_iff.mp (mt (degree_bound Q w θ δ i v) hv)).trans
      (Finsupp.notMem_support_iff.mp (mt (degree_bound Q w θ δ j v) hv)).symm

instance finiteIndex : Finite (Index Q w θ δ) :=
  Finite.of_injective (encode Q w θ δ) (encode_injective Q w θ δ)

instance indexFintype : Fintype (Index Q w θ δ) :=
  Fintype.ofFinite _

end TorusLocalization
