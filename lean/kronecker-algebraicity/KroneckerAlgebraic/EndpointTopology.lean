import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

set_option autoImplicit false

/-! Sequential limit sets for the supplementary endpoint results. -/
noncomputable section
namespace KroneckerAlgebraic
open Filter
open scoped Topology

/-- Limit values of R along sequences in I tending to a. -/
def endpointCluster (R : ℝ → ℝ) (I : Set ℝ) (a : ℝ) : Set ℝ :=
  {v | ∃ x : ℕ → ℝ, (∀ n, x n ∈ I) ∧
    Tendsto x atTop (𝓝 a) ∧ Tendsto (R ∘ x) atTop (𝓝 v)}

theorem cluster_subset_of_closed_range {R : ℝ → ℝ} {I : Set ℝ} {a : ℝ}
    (hclosed : IsClosed (R '' I)) : endpointCluster R I a ⊆ R '' I := by
  rintro v ⟨x, hx, _, hv⟩
  exact hclosed.mem_of_tendsto hv (Eventually.of_forall fun n => ⟨x n, hx n, rfl⟩)

theorem range_subset_cluster {R : ℝ → ℝ} {I : Set ℝ} {a : ℝ}
    (horbit : ∀ r ∈ I, ∃ x : ℕ → ℝ, (∀ n, x n ∈ I) ∧
      Tendsto x atTop (𝓝 a) ∧ ∀ n, R (x n) = R r) :
    R '' I ⊆ endpointCluster R I a := by
  rintro v ⟨r, hr, rfl⟩
  obtain ⟨x, hx, ha, hR⟩ := horbit r hr
  refine ⟨x, hx, ha, ?_⟩
  simpa only [Function.comp_def, hR] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => R r) atTop (𝓝 (R r)))

theorem cluster_eq_range {R : ℝ → ℝ} {I : Set ℝ} {a : ℝ}
    (hclosed : IsClosed (R '' I))
    (horbit : ∀ r ∈ I, ∃ x : ℕ → ℝ, (∀ n, x n ∈ I) ∧
      Tendsto x atTop (𝓝 a) ∧ ∀ n, R (x n) = R r) :
    endpointCluster R I a = R '' I :=
  Set.Subset.antisymm (cluster_subset_of_closed_range hclosed) (range_subset_cluster horbit)

theorem cluster_value_eq_limit {R : ℝ → ℝ} {I : Set ℝ} {a v l : ℝ}
    (hv : v ∈ endpointCluster R I a) (hl : Tendsto R (𝓝[I] a) (𝓝 l)) : v = l := by
  obtain ⟨x, hx, ha, hv⟩ := hv
  have hwithin : Tendsto x atTop (𝓝[I] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hx⟩
  exact tendsto_nhds_unique hv (hl.comp hwithin)

theorem no_limit_of_two_cluster_values {R : ℝ → ℝ} {I : Set ℝ} {a v w : ℝ}
    (hv : v ∈ endpointCluster R I a) (hw : w ∈ endpointCluster R I a) (hne : v ≠ w) :
    ¬ ∃ l : ℝ, Tendsto R (𝓝[I] a) (𝓝 l) := by
  rintro ⟨l, hl⟩
  exact hne ((cluster_value_eq_limit hv hl).trans (cluster_value_eq_limit hw hl).symm)

/-- Positivity and a pair of unequal values make the compact image a
nondegenerate interval with positive lower endpoint. -/
theorem positive_interval_image {R : ℝ → ℝ} {c d s t : ℝ}
    (hcd : c ≤ d) (hR : ContinuousOn R (Set.Icc c d))
    (hpos : ∀ r ∈ Set.Icc c d, 0 < R r)
    (hs : s ∈ Set.Icc c d) (ht : t ∈ Set.Icc c d) (hne : R s ≠ R t) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ R '' Set.Icc c d = Set.Icc a b := by
  let S := R '' Set.Icc c d
  have hcpt : IsCompact S := isCompact_Icc.image_of_continuousOn hR
  have hconn : IsConnected S := (isConnected_Icc hcd).image R hR
  have heq : S = Set.Icc (sInf S) (sSup S) := eq_Icc_of_connected_compact hconn hcpt
  have hlow : 0 < sInf S := by
    obtain ⟨r, hr, he⟩ := hcpt.sInf_mem hconn.nonempty
    rw [← he]
    exact hpos r hr
  have hlt : sInf S < sSup S := by
    have hs' : R s ∈ S := ⟨s, hs, rfl⟩
    have ht' : R t ∈ S := ⟨t, ht, rfl⟩
    rw [heq] at hs' ht'
    by_contra h
    apply hne
    have : sSup S ≤ sInf S := le_of_not_gt h
    exact (le_antisymm (hs'.2.trans (this.trans ht'.1))
      (ht'.2.trans (this.trans hs'.1)))
  exact ⟨sInf S, sSup S, hlow, hlt, heq⟩

end KroneckerAlgebraic
