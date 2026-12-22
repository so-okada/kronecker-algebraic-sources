import KroneckerBLMMRCut
import KroneckerBLMMRConvolution
import KroneckerBLMMREnumerationStatement
import KroneckerExchangeEuler

/-!
# Conditional assembly at the production signature

The finite combinatorial identity is derived from the two counts of
compatible gradings. The geometric comparison is an explicit hypothesis
of the final constructor and is absent from the counting statements.
-/

set_option autoImplicit false
noncomputable section
namespace BLMMRPrimitive
open Recurrence KroneckerScopedModuli KroneckerFiniteCoefficientIntegration
open KroneckerSourcePartitionSums KroneckerPublishedEnumerationApplication
open KroneckerAllMPublishedDatum

def direct (m r s : ℕ) : Table ℤ := fun p q =>
  (directPlus m r s p q, directMinus m r s p q)

/-- The two free-edge decompositions of the same compatible-grading count. -/
def Balance (m r s : ℕ) : Prop :=
  ∀ p q : ℕ, p < r → q < s →
    (direct m r s p q).1 + leftTail (binLeft m s) (direct m r s) p q =
    (direct m r s p q).2 + rightTail (binRight m r) (direct m r s) p q

/-- Isolate the degree-zero term of the finite binomial convolution. -/
private theorem split_sum (k p : ℕ) (f : ℕ → ℕ) :
    ((∑ i ∈ Finset.range (p + 1), k.choose i * f (p-i) : ℕ) : ℤ) =
      f p + ∑ i ∈ Finset.range p, (k.choose (i+1) : ℤ) * (f (p-(i+1)) : ℤ) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.cast_add, Nat.cast_sum,
    Nat.cast_mul]
  exact add_comm _ _

theorem balance (m r s : ℕ) : Balance m r s := by
  intro p q hp hq
  exact (split_sum (m * (s-q)) p (fun x => directPlus m r s x q)).symm.trans
    ((congrArg (fun n : ℕ => (n : ℤ))
      (two_convolutions m r s p q (by omega) (by omega) hp.le hq.le)).trans
        (split_sum (m * (r-p)) q (fun y => directMinus m r s p y)))

def computed (m a b r s : ℕ) : ℤ :=
  (solve a b r s (binLeft m s) (binRight m r) a b).1

/-- The geometric task uses only the integer recursion, with no path input.
The two coordinates of the recurrence are sink, source. -/
def EulerComparison (G : Geometry) : Prop :=
  ∀ m a b r s : ℕ, 3 ≤ m → 0 < a → 0 < b → a.Coprime b →
    a < r → b < s → delta r s a b = 1 →
    computed m a b r s = (m : ℤ) * G.euler (datum m b a)

theorem direct_solution {m a b r s : ℕ} (hr : a < r) (hs : b < s) :
    Solution a b r s (binLeft m s) (binRight m r) (direct m r s) := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [direct, directPlus_origin, directMinus_origin]
  · intro p q hp hq
    exact balance m r s p q (hp.trans_lt hr) (hq.trans_lt hs)
  · intro p q _ hq hn hd
    simp only [direct, directPlus_zero (m := m) hr0 hs0 (hq.trans hs.le) hn hd,
      Nat.cast_zero]
  · intro p q hp _ hn hd
    simp only [direct, directMinus_zero (m := m) hr0 hs0 (hp.trans hr.le) hn hd,
      Nat.cast_zero]

theorem coefficient_eq_computed {m a b r s : ℕ} (hm : 3 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hr : a < r) (hs : b < s) (hd : delta r s a b = 1) :
    PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = (computed m a b r s : ℚ) := by
  have spec := solve_spec a b r s (binLeft m s) (binRight m r)
    (fun _ _ hp _ hn => no_tie ha hr hd hp hn)
  have he : (directPlus m r s a b : ℤ) = computed m a b r s :=
    congrArg Prod.fst (Recurrence.unique (direct_solution (m := m) hr hs) spec a b le_rfl le_rfl)
  rw [counting_linear hm ha hb hc hr.le hs.le hd, ← he]
  simp

/-- The exact production conclusion conditional only on the separate
geometric comparison. No functional equation or geometric wall is used. -/
theorem finite_enumeration_of_comparison (G : Geometry) (hgeo : EulerComparison G) :
    Nonempty (FiniteEnumeration G) := by
  let B := BLMMR410.witness
  refine ⟨{ lambda := B.lambda, count := B.count, primitive_euler := ?_ }⟩
  intro m a b hm ha hb hc
  obtain ⟨r, s, hr, hs, hd⟩ := strict_frame ha hb hc
  let total (u v : ℕ) : ℚ :=
    ∑ P : Nat.Partition u × Nat.Partition v, (B.lambda u v P : ℚ) *
      sigWeight (incoming m).coeff (incoming m).coeff P
  have he := (B.expansion m a b 1 hm ha hb hc (by decide)).symm
  change total (1 * a) (1 * b) = PowerSeries.coeff 1 (B.wall m a b) at he
  have hcount : total a b = PowerSeries.coeff 1 (B.wall m a b) := by
    simpa only [one_mul] using he
  have hx : G.euler (datum m b a) = G.euler (datum m a b) := by
    rw [← G.euler_comparison, ← G.euler_comparison]
    exact KroneckerExchangeEuler.euler_eq m b a _ _
  change total a b = (m : ℚ) * (G.euler (datum m a b) : ℚ)
  rw [hcount]
  change PowerSeries.coeff 1 (BLMMR410.witness.wall m a b) = _
  rw [coefficient_eq_computed hm ha hb hc hr hs hd,
    hgeo m a b r s hm ha hb hc hr hs hd, hx]
  simp

end BLMMRPrimitive
end
