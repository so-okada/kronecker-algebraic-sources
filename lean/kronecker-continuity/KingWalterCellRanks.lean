import KingWalterDegreeZero

/-! Attaching one contractible open set along the homology of an odd sphere. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace KingWalterExperiment
open Module KroneckerOrdinarySingularEuler KingDimcaExperiment
open DifferentialGeometry.Homology

def EvenRanks (X : Type) [TopologicalSpace X] (r : ℕ → ℕ) : Prop :=
  Admissible (TopCat.of X) ∧ (∀ n, betti (TopCat.of X) n = r n) ∧ ∀ n, Odd n → r n = 0

theorem evenRanks_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {r : ℕ → ℕ} (e : X ≃ₜ Y) (h : EvenRanks Y r) : EvenRanks X r := by
  refine ⟨?_,?_,h.2.2⟩
  · exact admissible_of_homotopyEquiv (X := TopCat.of X) (Y := TopCat.of Y) e.toHomotopyEquiv h.1
  · intro n
    exact (betti_homotopyEquiv (X := TopCat.of X) (Y := TopCat.of Y) e.toHomotopyEquiv n).trans (h.2.1 n)

theorem attach_ranks (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hc : ∀ x : X, x ∈ U ∨ x ∈ V)
    [ContractibleSpace U] (r : ℕ → ℕ) (hv : EvenRanks V r)
    (k : ℕ) (hi : PunctureRanks (U ∩ V : Set X) (2*k)) :
    EvenRanks X (fun n => (if n = 2*k then 1 else 0) + r n) := by
  let Y := TopCat.of U
  let Z := TopCat.of V
  let I := TopCat.of (U ∩ V : Set X)
  have hu := contractible_admissible Y
  have hz : Admissible Z := hv.1
  have hai : Admissible I := by
    cases k with
    | zero =>
      let : IsEmpty I := hi
      exact empty_admissible I
    | succ k =>
      rw [Nat.mul_succ] at hi
      exact (show SphereRanks I (2*k+1) from hi).1
  have hx := admissible_of_two_open_cover X U V hU hV hc hu hz hai
  let D (j : ℕ) : Homology I j →ₗ[ℚ] (Homology Y j × Homology Z j) :=
    singularMayerVietorisDifferenceMap rationalCoefficients X U V j
  let S (j : ℕ) : (Homology Y j × Homology Z j) →ₗ[ℚ] Homology X j :=
    singularMayerVietorisSumMap rationalCoefficients X U V j
  have hb (j : ℕ) : (if j = 0 then 1 else 0) + r j =
      finrank ℚ (LinearMap.range (D j)) + finrank ℚ (LinearMap.range (S j)) := by
    let : FiniteDimensional ℚ (Homology Y j) := hu.1 j
    let : FiniteDimensional ℚ (Homology Z j) := hz.1 j
    rw [← contractible_betti Y, ← hv.2.1]
    unfold betti
    rw [← Module.finrank_prod]
    exact exact_rank (D j) (S j)
      (singularMayerVietoris_exact_sum rationalCoefficients X U V hU hV hc j)
  have hd (j : ℕ) : finrank ℚ (LinearMap.range (D j)) =
      (if j = 0 ∧ k ≠ 0 then 1 else 0) := by
    let : FiniteDimensional ℚ (Homology I j) := hai.1 j
    have hl : finrank ℚ (LinearMap.range (D j)) ≤ betti I j :=
      Nat.le.intro (D j).finrank_range_add_finrank_ker
    cases k with
    | zero =>
      let : IsEmpty I := hi
      rw [betti_empty I] at hl
      simp at hl ⊢
      exact hl
    | succ k =>
      rw [Nat.mul_succ] at hi
      have hs : SphereRanks I (2*k+1) := hi
      rw [hs.2] at hl
      by_cases hj : j = 0
      · subst j
        have hn : Nonempty I := by
          by_contra! h
          let : IsEmpty I := h
          have h0 := hs.2 0
          rw [betti_empty I] at h0
          simp at h0
        have hnz : D 0 ≠ 0 := difference_zero_ne X U V hn.some
        have hp : 0 < finrank ℚ (LinearMap.range (D 0)) := by
          by_contra! h
          have he := Nat.eq_zero_of_le_zero h
          have hh : Subsingleton (LinearMap.range (D 0)) :=
            (Module.finrank_zero_iff (R := ℚ)).mp he
          apply hnz
          apply LinearMap.ext
          intro v
          exact congrArg Subtype.val
            (hh.elim (⟨D 0 v,LinearMap.mem_range_self _ _⟩ : LinearMap.range (D 0)) 0)
        simp at hl ⊢
        omega
      · by_cases he : j = 2*k+1
        · have hr := hv.2.2 j ⟨k,he⟩
          have hbj := hb j
          rw [ite_eq_right hj,hr,zero_add] at hbj
          rw [ite_eq_right (fun h => hj h.1)]
          omega
        · simp [hj,he] at hl ⊢
          exact hl
  refine ⟨hx,?_,?_⟩
  · intro n
    change betti X n = (if n = 2*k then 1 else 0) + r n
    have hn := hb n
    rw [hd] at hn
    cases n with
    | zero =>
      have hs : Function.Surjective (S 0) :=
        singularMayerVietorisSumMap_zero_surjective rationalCoefficients X U V hc
      rw [LinearMap.range_eq_top.mpr hs,finrank_top] at hn
      change finrank ℚ (Homology X 0) = _
      split_ifs at hn ⊢ <;> omega
    | succ n =>
      let C : Homology X (n+1) →ₗ[ℚ] Homology I n :=
        (singularMayerVietorisConnectingMap rationalCoefficients X U V hU hV hc n).hom
      let : FiniteDimensional ℚ (Homology I n) := hai.1 n
      let : FiniteDimensional ℚ (Homology X (n+1)) := hx.1 (n+1)
      have bi : betti I n = finrank ℚ (LinearMap.range C) + finrank ℚ (LinearMap.range (D n)) :=
        exact_rank C (D n) (singularMayerVietoris_exact_difference rationalCoefficients X U V hU hV hc n)
      have bx : betti X (n+1) =
          finrank ℚ (LinearMap.range (S (n+1))) + finrank ℚ (LinearMap.range C) :=
        exact_rank (S (n+1)) C
          (singularMayerVietoris_exact_connecting rationalCoefficients X U V hU hV hc n)
      rw [hd] at bi
      rw [bx]
      cases k with
      | zero =>
        let : IsEmpty I := hi
        rw [betti_empty I] at bi
        simp at hn bi ⊢
        omega
      | succ k =>
        rw [Nat.mul_succ] at hi
        rw [(show SphereRanks I (2*k+1) from hi).2] at bi
        have hS : r (n+1) = finrank ℚ (LinearMap.range (S (n+1))) := by simpa using hn
        have hC : finrank ℚ (LinearMap.range C) = (if n = 2*k+1 then 1 else 0) := by
          simp only [ne_eq,Nat.succ_ne_zero,not_false_eq_true,and_true] at bi
          rw [add_comm (finrank ℚ (LinearMap.range C))] at bi
          exact (Nat.add_left_cancel bi).symm
        rw [← hS,hC,add_comm, Nat.mul_succ]
        simp
  · intro n hn
    change (if n = 2*k then 1 else 0) + r n = 0
    rw [hv.2.2 n hn]
    obtain ⟨l,hl⟩ := hn
    split <;> omega

end KingWalterExperiment
