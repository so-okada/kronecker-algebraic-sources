import FiniteGoodCoverHomology
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Euler additivity for the same rational singular homology as in the moduli problem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace KingWalterExperiment
open Module KroneckerOrdinarySingularEuler KingDimcaExperiment
open DifferentialGeometry.Homology

theorem exact_rank {E F G : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module ℚ E] [Module ℚ F] [Module ℚ G] [FiniteDimensional ℚ F]
    (f : E →ₗ[ℚ] F) (g : F →ₗ[ℚ] G) (h : Function.Exact f g) :
    finrank ℚ F = finrank ℚ (LinearMap.range f) + finrank ℚ (LinearMap.range g) := by
  have hk : LinearMap.ker g = LinearMap.range f := by
    ext x
    exact h x
  rw [add_comm, ← hk, g.finrank_range_add_finrank_ker]

def eulerPart (X : TopCat.{0}) (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.range N, (-1 : ℤ)^n * (betti X n : ℤ)

theorem euler_bound (X : TopCat.{0}) (hx : Admissible X) :
    ∃ b : ℕ, ∀ N ≥ b, ordinaryEuler X hx = eulerPart X N ∧ betti X N = 0 := by
  obtain ⟨b, hb⟩ := admissible_exists_homology_bound X hx
  have hz (n : ℕ) (hn : b ≤ n) : betti X n = 0 := by
    let := hb n hn
    exact Module.finrank_zero_of_subsingleton
  refine ⟨b, fun N hN => ⟨?_, hz N hN⟩⟩
  apply finsum_eq_sum_of_support_subset
  intro n hn
  apply Finset.mem_range.mpr
  by_contra! h
  exact hn (by simp [hz n (le_trans hN h)])

/-- The final connecting rank is the boundary term of the truncated alternating sum. -/
theorem euler_telescope (X I U V : TopCat.{0}) (p : ℕ → ℕ) (hp : p 0 = 0)
    (h : ∀ n, betti X n + betti I n = betti U n + betti V n + p n + p (n + 1)) (N : ℕ) :
    eulerPart X N + eulerPart I N - eulerPart U N - eulerPart V N =
      -(-1 : ℤ)^N * (p N : ℤ) := by
  induction N with
  | zero => simp [eulerPart, hp]
  | succ n ih =>
    have hn : (betti X n : ℤ) + betti I n =
        (betti U n : ℤ) + betti V n + p n + p (n+1) := by exact_mod_cast h n
    unfold eulerPart at *
    simp only [Finset.sum_range_succ, pow_succ]
    linear_combination ih + (-1 : ℤ)^n * hn

theorem euler_of_rank_relations (X I U V : TopCat.{0})
    (hx : Admissible X) (hi : Admissible I) (hu : Admissible U) (hv : Admissible V)
    (p : ℕ → ℕ) (hp : p 0 = 0)
    (h : ∀ n, betti X n + betti I n = betti U n + betti V n + p n + p (n + 1)) :
    ordinaryEuler X hx + ordinaryEuler I hi = ordinaryEuler U hu + ordinaryEuler V hv := by
  obtain ⟨a, ha⟩ := euler_bound X hx
  obtain ⟨b, hb⟩ := euler_bound I hi
  obtain ⟨c, hc⟩ := euler_bound U hu
  obtain ⟨d, hd⟩ := euler_bound V hv
  let N := a + b + c + d
  obtain ⟨ea, za⟩ := ha N (by omega)
  obtain ⟨eb, zb⟩ := hb N (by omega)
  have e := euler_telescope X I U V p hp h N
  have hz : p N = 0 := by have := h N; omega
  rw [hz, Nat.cast_zero, mul_zero] at e
  rw [ea, eb, (hc N (by omega)).1, (hd N (by omega)).1]
  omega

/-- Additivity including the degree-zero end of the unreduced sequence. -/
theorem euler_two_open (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hx : Admissible X) (hu : Admissible (TopCat.of U)) (hv : Admissible (TopCat.of V))
    (hi : Admissible (TopCat.of (U ∩ V : Set X))) :
    ordinaryEuler X hx + ordinaryEuler _ hi = ordinaryEuler _ hu + ordinaryEuler _ hv := by
  let Y := TopCat.of U
  let Z := TopCat.of V
  let I := TopCat.of (U ∩ V : Set X)
  let D (n : ℕ) : Homology I n →ₗ[ℚ] (Homology Y n × Homology Z n) :=
    singularMayerVietorisDifferenceMap rationalCoefficients X U V n
  let S (n : ℕ) : (Homology Y n × Homology Z n) →ₗ[ℚ] Homology X n :=
    singularMayerVietorisSumMap rationalCoefficients X U V n
  let C (n : ℕ) : Homology X (n+1) →ₗ[ℚ] Homology I n :=
    (singularMayerVietorisConnectingMap rationalCoefficients X U V hU hV hcover n).hom
  let p : ℕ → ℕ := fun n => Nat.casesOn n 0 (fun k => finrank ℚ (LinearMap.range (C k)))
  have bx (n : ℕ) : betti X n = finrank ℚ (LinearMap.range (S n)) + p n := by
    let : FiniteDimensional ℚ (Homology X n) := hx.1 n
    cases n with
    | zero =>
      have hs : Function.Surjective (S 0) :=
        singularMayerVietorisSumMap_zero_surjective rationalCoefficients X U V hcover
      rw [LinearMap.range_eq_top.mpr hs, finrank_top]
      exact (Nat.add_zero _).symm
    | succ k =>
      exact exact_rank (S (k+1)) (C k)
        (singularMayerVietoris_exact_connecting rationalCoefficients X U V hU hV hcover k)
  refine euler_of_rank_relations X I Y Z hx hi hu hv p rfl ?_
  intro n
  let : FiniteDimensional ℚ (Homology I n) := hi.1 n
  let : FiniteDimensional ℚ (Homology Y n) := hu.1 n
  let : FiniteDimensional ℚ (Homology Z n) := hv.1 n
  have bi : betti I n = p (n+1) + finrank ℚ (LinearMap.range (D n)) :=
    exact_rank (C n) (D n)
      (singularMayerVietoris_exact_difference rationalCoefficients X U V hU hV hcover n)
  have bs : betti Y n + betti Z n =
      finrank ℚ (LinearMap.range (D n)) + finrank ℚ (LinearMap.range (S n)) := by
    unfold betti
    rw [← Module.finrank_prod]
    exact exact_rank (D n) (S n)
      (singularMayerVietoris_exact_sum rationalCoefficients X U V hU hV hcover n)
  rw [bx, bi, bs]
  omega

/-- Package finiteness with an exact value so that computations can be composed. -/
def HasEuler (X : Type) [TopologicalSpace X] (k : ℤ) : Prop :=
  ∃ h : Admissible (TopCat.of X), ordinaryEuler (TopCat.of X) h = k

theorem transfer_euler {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℤ}
    (e : X ≃ₜ Y) (hy : HasEuler Y k) : HasEuler X k := by
  obtain ⟨h, rfl⟩ := hy
  refine ⟨admissible_of_homotopyEquiv (X := TopCat.of X) (Y := TopCat.of Y)
    e.toHomotopyEquiv h, ?_⟩
  exact ordinaryEuler_iso (TopCat.isoOfHomeo e) _ _

theorem contractible_euler (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    HasEuler X 1 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  refine ⟨contractible_admissible (TopCat.of X), ?_⟩
  rw [← ordinaryEuler_singleton (TopCat.of Unit)]
  unfold ordinaryEuler
  congr 1
  funext n
  rw [betti_homotopyEquiv (X := TopCat.of X) (Y := TopCat.of Unit) e n]

theorem empty_euler (X : Type) [TopologicalSpace X] [IsEmpty X] : HasEuler X 0 :=
  ⟨empty_admissible (TopCat.of X), ordinaryEuler_empty _⟩

theorem union_euler {X : Type} [TopologicalSpace X] {U V : Set X} {u v i : ℤ}
    (hU : IsOpen U) (hV : IsOpen V) (hu : HasEuler U u) (hv : HasEuler V v)
    (hi : HasEuler (U ∩ V : Set X) i) : HasEuler (U ∪ V : Set X) (u + v - i) := by
  let Y := TopCat.of (U ∪ V : Set X)
  let U' : Set Y := Subtype.val ⁻¹' U
  let V' : Set Y := Subtype.val ⁻¹' V
  obtain ⟨ha, ea⟩ : HasEuler U' u :=
    transfer_euler (subsetPreimageHomeomorph (U ∪ V) U Set.subset_union_left) hu
  obtain ⟨hb, eb⟩ : HasEuler V' v :=
    transfer_euler (subsetPreimageHomeomorph (U ∪ V) V Set.subset_union_right) hv
  obtain ⟨hc, ec⟩ : HasEuler (U' ∩ V' : Set Y) i :=
    transfer_euler (subsetPreimageHomeomorph (U ∪ V) (U ∩ V)
      (Set.inter_subset_left.trans Set.subset_union_left)) hi
  have hU' : IsOpen U' := hU.preimage continuous_subtypeVal
  have hV' : IsOpen V' := hV.preimage continuous_subtypeVal
  have hY := admissible_of_two_open_cover Y U' V' hU' hV' (fun x => x.property) ha hb hc
  refine ⟨hY, eq_sub_iff_add_eq.mpr ?_⟩
  rw [← ea, ← eb, ← ec]
  exact euler_two_open Y U' V' hU' hV' (fun x => x.property) hY ha hb hc

/-- Compute inside a subspace B without requiring B to be open. -/
theorem relative_union_euler {X : Type} [TopologicalSpace X] {B U V : Set X} {u v i : ℤ}
    (hU : IsOpen U) (hV : IsOpen V) (hu : HasEuler (B ∩ U : Set X) u)
    (hv : HasEuler (B ∩ V : Set X) v) (hi : HasEuler (B ∩ (U ∩ V) : Set X) i) :
    HasEuler (B ∩ (U ∪ V) : Set X) (u + v - i) := by
  let e (S : Set X) : (Subtype.val ⁻¹' S : Set B) ≃ₜ (B ∩ S : Set X) :=
    { toFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  apply transfer_euler (e (U ∪ V)).symm
  let U' : Set B := Subtype.val ⁻¹' U
  let V' : Set B := Subtype.val ⁻¹' V
  have hU' : IsOpen U' := hU.preimage continuous_subtypeVal
  have hV' : IsOpen V' := hV.preimage continuous_subtypeVal
  have ha : HasEuler U' u := transfer_euler (e U) hu
  have hb : HasEuler V' v := transfer_euler (e V) hv
  have hc := transfer_euler (e (U ∩ V)) hi
  rw [Set.preimage_inter] at hc
  rw [Set.preimage_union]
  exact union_euler (X := B) (U := U') (V := V') (u := u) (v := v) (i := i) hU' hV' ha hb hc

theorem relative_disjoint_euler {X : Type} [TopologicalSpace X] {B U V : Set X} {u v : ℤ}
    (hU : IsOpen U) (hV : IsOpen V) (hd : ∀ x ∈ U, x ∉ V)
    (hu : HasEuler (B ∩ U : Set X) u) (hv : HasEuler (B ∩ V : Set X) v) :
    HasEuler (B ∩ (U ∪ V) : Set X) (u + v) := by
  have he : IsEmpty (B ∩ (U ∩ V) : Set X) :=
    ⟨fun x => hd x.val x.property.2.1 x.property.2.2⟩
  simpa only [sub_zero] using relative_union_euler hU hV hu hv (empty_euler _)

end KingWalterExperiment
