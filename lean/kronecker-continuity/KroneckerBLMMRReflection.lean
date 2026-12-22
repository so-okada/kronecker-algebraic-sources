import KroneckerBLMMRReflectionOutput

/-!
# Reflection symmetry of the actual primitive coefficient

The polynomial lift acts on the two finite arrays. Uniqueness on
the reflected rectangle transfers its primitive component to the
counting series. No moduli space occurs in this proof.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive
open Recurrence Mutation

theorem computed_reflection {m a b r s : ℕ}
    (ha : 0 < a) (hr : a < r) (hs : b < s) (hd : delta r s a b = 1)
    (hb : b < m*a) :
    computed m a b r s = computed m (m*a-b) a (m*r-s) r := by
  obtain ⟨hsm,ht,hd'⟩ := reflected_frame ha hr hd hb
  have spec := solve_spec a b r s (binLeft m s) (binRight m r)
    (fun _ _ hp _ hn => no_tie ha hr hd hp hn)
  obtain ⟨E,N,z⟩ := exists_lift ha hr hs hd hb spec
  have spec' := solve_spec (m*a-b) a (m*r-s) r (binLeft m r) (binRight m (m*r-s))
    (fun _ _ hp _ hn => no_tie (Nat.sub_pos_of_lt hb) ht hd' hp hn)
  have e := Recurrence.unique (z.solution hr hsm ht) spec' (m*a-b) a le_rfl le_rfl
  exact (z.reflected_target hb.le).symm.trans (congrArg Prod.fst e)

theorem coefficient_reflection {m a b : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (h : b < m*a) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) =
      PowerSeries.coeff 1 (BLMMR410.witness.wall m (m*a-b) a) := by
  obtain ⟨r,s,hr,hs,hd⟩ := strict_frame ha hb hc
  obtain ⟨_,ht,hd'⟩ := reflected_frame ha hr hd h
  rw [coefficient_eq_computed hm ha hb hc hr hs hd,
    coefficient_eq_computed hm (Nat.sub_pos_of_lt h) ha (coprime_reflect hc h.le) ht hr hd',
    computed_reflection ha hr hs hd h]

end BLMMRPrimitive
end
