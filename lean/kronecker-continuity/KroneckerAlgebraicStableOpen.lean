import KroneckerReinekeGeneralGIT
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Determinant
import KroneckerAlgebraicDeckPoints

/-!
# Finite polynomial families for the change of basis action (§2.1)

Translations of a polynomial in matrix entries lift to a finite coefficient
space. The action there is compatible with taking adjoints. We keep redundant
coordinates so that products use the ordinary tensor product inner product.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

namespace Reineke.Saturation
open KroneckerPublishedModuli KroneckerRingQuiverFamilies Reineke.Coordinates
open KingWalterExperiment KingDimcaExperiment KroneckerKingCharacter
open KroneckerPublishedIndivisibility
open scoped Matrix ComplexConjugate
variable {D : Datum}

abbrev GroupAt (D : Datum) := Gauge D.dimension ℂ
abbrev act (D : Datum) := gauge D.source D.target D.dimension (R := ℂ)
abbrev wt (D : Datum) (g : GroupAt D) (n : ℕ) : ℂ := factor (D := D) g n

def dag (D : Datum) (g : GroupAt D) : GroupAt D := fun v =>
  ⟨(g v).valᴴ, (g v).invᴴ, by rw [← Matrix.conjTranspose_mul,Units.inv_val,Matrix.conjTranspose_one],
    by rw [← Matrix.conjTranspose_mul,Units.val_inv,Matrix.conjTranspose_one]⟩

theorem wt_dag (g : GroupAt D) (n : ℕ) :
    wt D (dag D g) n = conj (wt D g n) := by
  let u (h : GroupAt D) (v : D.V) := determinantUnit D.dimension ℂ h v ^ kingWeight D v
  have hv (h : GroupAt D) : wt D h n = (∏ v, (u h v : ℂ)) ^ n := by
    change (↑((∏ v, u h v) ^ n) : ℂ) = _
    rw [Units.val_pow_eq_pow_val]
    exact congrArg (fun z : ℂ => z ^ n) (map_prod (Units.coeHom ℂ) (u h) Finset.univ)
  rw [hv,hv,map_pow,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  unfold u
  rw [Units.val_zpow_eq_zpow_val,Units.val_zpow_eq_zpow_val,map_zpow₀]
  exact congrArg (fun z : ℂ => z ^ kingWeight D v) (Matrix.det_conjTranspose (g v).val)

theorem poly_ext {p q : King.Poly D}
    (h : ∀ A : Ambient D, value (D := D) p A = value (D := D) q A) : p = q := by
  apply MvPolynomial.funext
  intro x
  exact h (fun a i j => x ⟨a,i,j⟩)

structure FamilyRep (D : Datum) where
  ι : Type
  fin : Fintype ι
  poly : ι → King.Poly D
  mat : GroupAt D → ι → ι → ℂ
  adj : ∀ g i j, mat (dag D g) i j = conj (mat g j i)
  law : ∀ g i (A : Ambient D), value (D := D) (poly i) (act D g A) =
    ∑ j, mat g i j * value (D := D) (poly j) A

attribute [instance] FamilyRep.fin

namespace FamilyRep
variable (U V : FamilyRep D)

def combine (x : U.ι → ℂ) : King.Poly D :=
  ∑ i, MvPolynomial.C (x i) * U.poly i

theorem read (x : U.ι → ℂ) (A : Ambient D) :
    value (D := D) (U.combine x) A = ∑ i, x i * value (D := D) (U.poly i) A := by
  simp only [combine,value,map_sum,map_mul,MvPolynomial.eval_C]

def move (g : GroupAt D) (x : U.ι → ℂ) (j : U.ι) := ∑ i, x i * U.mat g i j

theorem translate (g : GroupAt D) (x : U.ι → ℂ) (A : Ambient D) :
    value (D := D) (U.combine (U.move g x)) A =
      value (D := D) (U.combine x) (act D g A) := by
  rw [read,read]
  simp only [move,U.law,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

def plus : FamilyRep D where
  ι := U.ι ⊕ V.ι
  fin := inferInstance
  poly := Sum.elim U.poly V.poly
  mat g := Sum.elim (fun i => Sum.elim (U.mat g i) (fun _ => 0))
    (fun i => Sum.elim (fun _ => 0) (V.mat g i))
  adj := by rintro g (i|i) (j|j) <;> simp [U.adj,V.adj]
  law := by rintro g (i|i) A <;> simp [Fintype.sum_sum_type,U.law,V.law]

theorem plus_combine (x : U.ι ⊕ V.ι → ℂ) :
    (U.plus V).combine x = U.combine (x ∘ Sum.inl) + V.combine (x ∘ Sum.inr) := by
  simp only [combine,plus,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]

theorem plus_move_left (g : GroupAt D) (x : U.ι ⊕ V.ι → ℂ) (j : U.ι) :
    (U.plus V).move g x (.inl j) = U.move g (x ∘ Sum.inl) j := by
  simp [move,plus,Fintype.sum_sum_type]

theorem plus_move_right (g : GroupAt D) (x : U.ι ⊕ V.ι → ℂ) (j : V.ι) :
    (U.plus V).move g x (.inr j) = V.move g (x ∘ Sum.inr) j := by
  simp [move,plus,Fintype.sum_sum_type]

def tensor : FamilyRep D where
  ι := U.ι × V.ι
  fin := inferInstance
  poly i := U.poly i.1 * V.poly i.2
  mat g i j := U.mat g i.1 j.1 * V.mat g i.2 j.2
  adj := by intros; rw [U.adj,V.adj,map_mul]
  law := by
    intro g i A
    rw [show ∀ p q : King.Poly D, value (D := D) (p*q) (act D g A) =
      value (D := D) p (act D g A) * value (D := D) q (act D g A) from
        fun p q => map_mul (MvPolynomial.eval _) p q,U.law,V.law,Fintype.sum_prod_type]
    simp only [value,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

def arrow (D : Datum) (a : D.A) : FamilyRep D where
  ι := Fin (D.dimension (D.target a)) × Fin (D.dimension (D.source a))
  fin := inferInstance
  poly i := MvPolynomial.X ⟨a,i⟩
  mat g i j := (g (D.target a)).val i.1 j.1 * (g (D.source a)).inv j.2 i.2
  adj := by
    intro g i j
    change conj ((g (D.target a)).val j.1 i.1) * conj ((g (D.source a)).inv i.2 j.2) = _
    rw [map_mul]
  law := by
    intro g i A
    simp only [value,MvPolynomial.eval_X,entries]
    change ((g (D.target a)).val * A a * (g (D.source a)).inv) i.1 i.2 = _
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem present (p : King.Poly D) : ∃ U : FamilyRep D, ∃ x, U.combine x = p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    let U : FamilyRep D := ⟨Unit,inferInstance,fun _ => MvPolynomial.C c,
      fun _ _ _ => 1,by simp,by simp [value]⟩
    exact ⟨U,fun _ => 1, by simp [combine,U]⟩
  | add p q hp hq =>
    obtain ⟨U,x,rfl⟩ := hp
    obtain ⟨V,y,rfl⟩ := hq
    refine ⟨U.plus V,Sum.elim x y,?_⟩
    rw [plus_combine]
    rfl
  | mul_X p i hp =>
    obtain ⟨U,x,rfl⟩ := hp
    obtain ⟨a,k⟩ := i
    refine ⟨U.tensor (arrow D a),fun j => if j.2 = k then x j.1 else 0,?_⟩
    simp [combine,tensor,arrow,Fintype.sum_prod_type,Finset.sum_mul,mul_assoc,
      apply_ite MvPolynomial.C,ite_mul]

def twist {m : ℕ} (f : Form D m) : FamilyRep D where
  ι := U.ι
  fin := U.fin
  poly i := f.poly * U.poly i
  mat g i j := wt D g m * U.mat g i j
  adj := by intros; rw [wt_dag,U.adj,map_mul]
  law := by
    intro g i A
    have h := f.law g A
    have k := U.law g i A
    unfold value at *
    rw [map_mul,h,k]
    simp only [map_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold wt
    ring

theorem twist_combine {m : ℕ} (f : Form D m) (x : U.ι → ℂ) :
    (U.twist f).combine x = f.poly * U.combine x := by
  simp only [twist,combine,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end FamilyRep
end Reineke.Saturation

/-!
# Lifting a semi-invariant through evaluation on an invariant subset

For the stable charts of Definition 7.75(3), we need only finite-dimensional
orthogonal projection. The kernel of evaluation is invariant under all adjoints,
so the unique lift orthogonal to that kernel transforms by the given character.
-/
namespace Reineke.Saturation
open KroneckerPublishedModuli KroneckerRingQuiverFamilies Reineke.Coordinates
open KingWalterExperiment KingDimcaExperiment KroneckerKingCharacter
open KroneckerPublishedIndivisibility
open scoped Matrix ComplexConjugate
variable {D : Datum}

open scoped InnerProductSpace

def InvariantOn (D : Datum) (Z : Set (Ambient D)) : Prop :=
  ∀ (g : GroupAt D) (A : Ambient D), A ∈ Z → act D g A ∈ Z

namespace FamilyRep
variable (U : FamilyRep D)

abbrev Coeff := EuclideanSpace ℂ U.ι

def action (g : GroupAt D) (x : U.Coeff) : U.Coeff := WithLp.toLp 2 (U.move g x)

theorem adjoint (g : GroupAt D) (x y : U.Coeff) :
    inner ℂ x (U.action g y) = inner ℂ (U.action (dag D g) x) y := by
  change (∑ i, U.move g y i * conj (x i)) = ∑ i, y i * conj (U.move (dag D g) x i)
  simp only [move,U.adj,map_sum,map_mul,starRingEnd_self_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def atPoint (A : Ambient D) : U.Coeff →ₗ[ℂ] ℂ where
  toFun x := value (D := D) (U.combine x) A
  map_add' := by
    intro x y
    simp only [read,PiLp.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [read,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]

def nullSpace (Z : Set (Ambient D)) : Submodule ℂ U.Coeff where
  carrier := {x | ∀ A ∈ Z, U.atPoint A x = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro x y hx hy A h
    rw [map_add,hx A h,hy A h,add_zero]
  smul_mem' := by
    intro z x hx A h
    rw [map_smul,hx A h,smul_zero]

theorem at_action (g : GroupAt D) (x : U.Coeff) (A : Ambient D) :
    U.atPoint A (U.action g x) = U.atPoint (act D g A) x :=
  U.translate g x A

def Eigen (n : ℕ) (x : U.ι → ℂ) : Prop :=
  ∀ (g : GroupAt D) (i : U.ι), U.move g x i = wt D g n * x i

theorem eigenlift {Z : Set (Ambient D)} (hZ : InvariantOn D Z)
    {n : ℕ} (f : Form D n) (x : U.ι → ℂ)
    (hx : ∀ A ∈ Z, value (D := D) (U.combine x) A = value (D := D) f.poly A) :
    ∃ y, U.Eigen n y ∧ ∀ A ∈ Z,
      value (D := D) (U.combine y) A = value (D := D) f.poly A := by
  let K := U.nullSpace Z
  let v : U.Coeff := WithLp.toLp 2 x
  let y := v - K.starProjection v
  have hy : y ∈ Kᗮ := K.sub_starProjection_mem_orthogonal v
  have he (A : Ambient D) (h : A ∈ Z) : U.atPoint A y = value (D := D) f.poly A := by
    have hk : U.atPoint A (K.starProjection v) = 0 := (K.starProjection_apply_mem v) A h
    unfold y
    rw [map_sub,hk,sub_zero]
    exact hx A h
  refine ⟨fun i => y i,?_,he⟩
  intro g i
  have ht : U.action g y ∈ Kᗮ := by
    apply (K.mem_orthogonal _).mpr
    intro u hu
    rw [adjoint]
    apply (K.mem_orthogonal _).mp hy
    intro A h
    rw [at_action]
    exact hu _ (hZ _ A h)
  have h0 : U.action g y - wt D g n • y ∈ K := by
    intro A h
    rw [map_sub,map_smul,at_action,he _ (hZ _ A h),he _ h,smul_eq_mul,sub_eq_zero]
    exact f.law g A
  have h1 := Kᗮ.sub_mem ht (Kᗮ.smul_mem (wt D g n) hy)
  have eq := sub_eq_zero.mp (inner_self_eq_zero.mp ((K.mem_orthogonal _).mp h1 _ h0))
  exact congrArg (fun z : U.Coeff => z i) eq

end FamilyRep
end Reineke.Saturation

/-!
# Homogeneous ideal membership after lifting coefficients

For a polynomial combination of forms in an ideal of the semi-invariant
ring, choose a bound on their degrees. In every degree above that bound,
a character eigenvector in the coefficient space gives a combination in
the graded ring. This is the ideal calculation for the charts of §7.
-/
namespace Reineke.Saturation
open KroneckerPublishedModuli KroneckerRingQuiverFamilies Reineke.Coordinates
open KingWalterExperiment KingDimcaExperiment KroneckerKingCharacter
open KroneckerPublishedIndivisibility
open scoped Matrix ComplexConjugate
variable {D : Datum}

open Polynomial
variable {Z : Set (Ambient D)} {P : Ideal (King.Ring D)} {n : ℕ}

def Liftable (Z : Set (Ambient D)) (P : Ideal (King.Ring D)) (n : ℕ) (p : King.Poly D) : Prop :=
  ∃ (U : FamilyRep D) (x : U.ι → ℂ),
    (∀ A ∈ Z, value (D := D) (U.combine x) A = value (D := D) p A) ∧
    ∀ y, U.Eigen n y → ∃ r ∈ P, r.val = monomial n (U.combine y)

theorem lift_add {p q : King.Poly D} (hp : Liftable Z P n p) (hq : Liftable Z P n q) :
    Liftable Z P n (p + q) := by
  obtain ⟨U,x,hx,hU⟩ := hp
  obtain ⟨V,y,hy,hV⟩ := hq
  refine ⟨U.plus V,Sum.elim x y,?_,?_⟩
  · intro A h
    rw [FamilyRep.plus_combine]
    change value (D := D) (U.combine x + V.combine y) A = _
    have a := hx A h
    have b := hy A h
    unfold value at *
    rw [map_add,map_add,a,b]
  · intro z hz
    obtain ⟨a,ha,ea⟩ := hU (z ∘ Sum.inl) (by
      intro g i
      rw [← FamilyRep.plus_move_left]
      exact hz g (.inl i))
    obtain ⟨b,hb,eb⟩ := hV (z ∘ Sum.inr) (by
      intro g i
      rw [← FamilyRep.plus_move_right]
      exact hz g (.inr i))
    refine ⟨a+b,P.add_mem ha hb,?_⟩
    change a.val + b.val = _
    rw [ea,eb,FamilyRep.plus_combine,map_add]

theorem lift_multiple {m : ℕ} (f : Form D m) (hf : King.homogeneous f ∈ P)
    (hm : m ≤ n) (q : King.Poly D) : Liftable Z P n (f.poly * q) := by
  obtain ⟨U,x,rfl⟩ := FamilyRep.present q
  refine ⟨U.twist f,x,by intros; rw [FamilyRep.twist_combine],?_⟩
  intro y hy
  have hm' : m + (n-m) = n := Nat.add_sub_of_le hm
  have h (g : GroupAt D) (i : U.ι) : U.move g y i = wt D g (n-m) * y i := by
    apply mul_left_cancel₀ (show wt D g m ≠ 0 from (factor (D := D) g m).ne_zero)
    have ha : wt D g m * wt D g (n-m) = wt D g n := by
      unfold wt Coordinates.factor
      rw [← Units.val_mul,← pow_add,hm']
    rw [← mul_assoc,ha,← hy g i]
    change wt D g m * (∑ j, y j * U.mat g j i) = ∑ j, y j * (wt D g m * U.mat g j i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let b : Form D (n-m) := ⟨U.combine y,by
    intro g A
    rw [← U.translate,FamilyRep.read,FamilyRep.read,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h,mul_assoc]⟩
  refine ⟨King.homogeneous f * King.homogeneous b,P.mul_mem_right _ hf,?_⟩
  change monomial m f.poly * monomial (n-m) (U.combine y) = _
  rw [monomial_mul_monomial,hm',FamilyRep.twist_combine]

theorem lift_vanishing {p : King.Poly D} (h : ∀ A ∈ Z, value (D := D) p A = 0) :
    Liftable Z P n p := by
  let f : Form D 0 := ⟨0,by simp [value]⟩
  have hf : King.homogeneous f = 0 := Subtype.ext (map_zero (monomial 0))
  obtain ⟨U,x,hx,hu⟩ := lift_multiple (Z := Z) f (P := P) (hf.symm ▸ P.zero_mem)
    (Nat.zero_le n) 0
  exact ⟨U,x,fun A hA => (hx A hA).trans (by rw [h A hA]; simp [f,value]),hu⟩

def combinations (Z : Set (Ambient D)) (P : Ideal (King.Ring D)) : Ideal (King.Poly D) where
  carrier := {p | ∃ k : ℕ, ∀ n ≥ k, ∀ q, Liftable Z P n (p*q)}
  zero_mem' := ⟨0,fun _ _ _ => lift_vanishing (by simp [value])⟩
  add_mem' := by
    rintro a b ⟨i,hi⟩ ⟨j,hj⟩
    refine ⟨max i j,fun n h q => ?_⟩
    rw [add_mul]
    exact lift_add (hi n (le_trans (le_max_left _ _) h) q) (hj n (le_trans (le_max_right _ _) h) q)
  smul_mem' := by
    rintro a b ⟨i,hi⟩
    refine ⟨i,fun n h q => ?_⟩
    rw [smul_eq_mul,mul_comm a b,mul_assoc]
    exact hi n h (a*q)

theorem lift_form (hZ : InvariantOn D Z) (f : Form D n) (h : Liftable Z P n f.poly) :
    ∃ b : Form D n, King.homogeneous b ∈ P ∧
      ∀ A ∈ Z, value (D := D) b.poly A = value (D := D) f.poly A := by
  obtain ⟨U,x,hx,hu⟩ := h
  obtain ⟨y,hy,he⟩ := U.eigenlift hZ f x hx
  obtain ⟨r,hr,er⟩ := hu y hy
  refine ⟨King.extract r n,?_,?_⟩
  · have eq : King.homogeneous (King.extract r n) = r := by
      apply Subtype.ext
      change monomial n (r.val.coeff n) = r.val
      rw [er,coeff_monomial,Finsupp.single_eq_same]
    rwa [eq]
  · intro A hA
    change value (D := D) (r.val.coeff n) A = _
    rw [er,coeff_monomial,Finsupp.single_eq_same]
    exact he A hA

end Reineke.Saturation

/-!
# Lifting a homogeneous prime or separating it by a chart

Given a homogeneous prime on a distinguished chart and an invariant subset Z,
either a tuple in the algebraic closure of Z realizes its vanishing conditions
on the chart, or a positive-degree semi-invariant outside the prime vanishes
on Z. This is the common step in both inclusions for Definition 7.75(3).
-/
namespace Reineke.Saturation
open KroneckerPublishedModuli KroneckerRingQuiverFamilies Reineke.Coordinates
open KingWalterExperiment KingDimcaExperiment KroneckerKingCharacter
open KroneckerPublishedIndivisibility
open scoped Matrix ComplexConjugate
variable {D : Datum}

variable {Z : Set (Ambient D)} {P : Ideal (King.Ring D)} {d : ℕ}

def Zeros (D : Datum) (Z : Set (Ambient D)) (p : King.Poly D) :=
  ∀ A ∈ Z, value (D := D) p A = 0

def Vanishes (P : Ideal (King.Ring D)) (A : Ambient D) :=
  ∀ i (b : Form D i), King.homogeneous b ∈ P → value (D := D) b.poly A = 0

def OnClosure (D : Datum) (Z : Set (Ambient D)) (A : Ambient D) :=
  ∀ p, Zeros D Z p → value (D := D) p A = 0

def powerForm (f : Form D d) (k : ℕ) : Form D (d*k) where
  poly := f.poly ^ k
  law := by
    intro g A
    have h := f.law g A
    unfold value at *
    rw [map_pow,map_pow,h,mul_pow]
    simp only [Coordinates.factor,pow_mul,Units.val_pow_eq_pow_val]

theorem homogeneous_power (f : Form D d) (k : ℕ) :
    King.homogeneous (powerForm f k) = King.homogeneous f ^ k := by
  apply Subtype.ext
  change Polynomial.monomial (d*k) (f.poly ^ k) = (Polynomial.monomial d f.poly) ^ k
  induction k with
  | zero =>
    rw [Nat.mul_zero,pow_zero,pow_zero]
    exact map_one (Polynomial.C : King.Poly D →+* Polynomial (King.Poly D))
  | succ k ih => rw [pow_succ,pow_succ,← ih,Polynomial.monomial_mul_monomial,Nat.mul_succ]

theorem radical (Z : Set (Ambient D)) (P : Ideal (King.Ring D)) (p : King.Poly D)
    (h : ∀ A : Ambient D, OnClosure D Z A → Vanishes P A → value (D := D) p A = 0) :
    p ∈ (combinations Z P).radical := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) (combinations Z P),
    MvPolynomial.mem_vanishingIdeal_iff]
  intro x hx
  let A : Ambient D := fun a i j => x ⟨a,i,j⟩
  have H (q) (hq : q ∈ combinations Z P) : value (D := D) q A = 0 :=
    MvPolynomial.mem_zeroLocus_iff.mp hx q hq
  apply h A
  · intro q hq
    apply H
    refine ⟨0,fun _ _ b => lift_vanishing ?_⟩
    intro B hB
    have he := hq B hB
    unfold value at he ⊢
    rw [map_mul,he,zero_mul]
  · intro i f hf
    exact H f.poly ⟨i,fun _ hi q => lift_multiple f hf hi q⟩

theorem separate_or_lift (hZ : InvariantOn D Z) (hP : P.IsPrime)
    (f : Form D d) (hd : 0 < d) (hf : King.homogeneous f ∉ P) :
    (∃ A : Ambient D, OnClosure D Z A ∧ Vanishes P A ∧ value (D := D) f.poly A ≠ 0) ∨
    (∃ n, 0 < n ∧ ∃ b : Form D n, King.homogeneous b ∉ P ∧ Zeros D Z b.poly) := by
  by_cases ex : ∃ A : Ambient D, OnClosure D Z A ∧ Vanishes P A ∧ value (D := D) f.poly A ≠ 0
  · exact Or.inl ex
  right
  obtain ⟨m,hm⟩ := radical Z P f.poly (fun A hA v => by
    by_contra hn
    exact ex ⟨A,hA,v,hn⟩)
  obtain ⟨k,hk⟩ := hm
  let t := m + (k+1)
  have ht : 0 < t := by unfold t; omega
  have hn : k ≤ d*t := le_trans (by unfold t; omega : k ≤ t) (Nat.le_mul_of_pos_left t hd)
  have hv : Liftable Z P (d*t) (powerForm f t).poly := by
    change Liftable Z P (d*t) (f.poly ^ (m + (k+1)))
    rw [pow_add]
    exact hk _ hn _
  obtain ⟨b,hb,he⟩ := lift_form hZ (powerForm f t) hv
  let r := King.homogeneous (powerForm f t) - King.homogeneous b
  have hr : r ∈ King.grade D (d*t) :=
    sub_mem (King.homogeneous_mem _) (King.homogeneous_mem _)
  refine ⟨d*t,Nat.mul_pos hd ht,King.extract r (d*t),?_,?_⟩
  · rw [King.recover hr]
    intro h
    have e : r + King.homogeneous b = King.homogeneous f ^ t :=
      (sub_add_cancel (King.homogeneous (powerForm f t)) (King.homogeneous b)).trans
        (homogeneous_power f t)
    have hp : King.homogeneous f ^ t ∈ P :=
      Eq.mp (congrArg (fun a : King.Ring D => a ∈ P) e) (P.add_mem h hb)
    exact hf ((hP.pow_mem_iff_mem _ ht).mp hp)
  · intro A hA
    change value (D := D) ((Polynomial.monomial (d*t) (powerForm f t).poly -
      Polynomial.monomial (d*t) b.poly).coeff (d*t)) A = 0
    have eq := he A hA
    unfold value at eq ⊢
    simp only [Polynomial.coeff_sub,Polynomial.coeff_monomial,Finsupp.single_eq_same,
      map_sub,eq,sub_self]

theorem lift_chart (hP : P.IsPrime) (f : Form D d) (hd : 0 < d)
    (hf : King.homogeneous f ∉ P) :
    ∃ A : Ambient D, Vanishes P A ∧ value (D := D) f.poly A ≠ 0 := by
  rcases separate_or_lift (Z := Set.univ) (fun _ _ _ => Set.mem_univ _) hP f hd hf with
    ⟨A,_,hA,ha⟩ | ⟨n,_,b,hb,he⟩
  · exact ⟨A,hA,ha⟩
  · have h0 : b.poly = 0 := poly_ext (fun A => (he A (Set.mem_univ _)).trans (by simp [value]))
    have h : King.homogeneous b = 0 := by
      apply Subtype.ext
      change Polynomial.monomial n b.poly = 0
      rw [h0,map_zero]
    exact False.elim (hb (h.symm ▸ P.zero_mem))

end Reineke.Saturation

/-!
# Scalar stabilizers and stable charts (§2.1, Definition 7.75)

The nonscalar stabilizer locus is invariant. A determinant separates
each stable tuple from this locus. Conversely a positive-degree form
vanishing on the locus forces strict stability wherever it is nonzero.
-/
namespace Reineke.Saturation
open KroneckerPublishedModuli KroneckerRingQuiverFamilies Reineke.Coordinates
open KingWalterExperiment KingDimcaExperiment KroneckerKingCharacter
open KroneckerPublishedIndivisibility
open scoped Matrix ComplexConjugate
variable {D : Datum}

open scoped Matrix.Norms.Elementwise

def bad (D : Datum) : Set (Ambient D) :=
  {A | ∃ g : BasisChanges D, basisAction D g A = A ∧
    ∀ c : ℂˣ, g ≠ scalarDiagonal D.dimension c}

theorem bad_invariant (g : BasisChanges D) (A : Ambient D) (h : A ∈ bad D) :
    basisAction D g A ∈ bad D := by
  obtain ⟨t,ht,hn⟩ := h
  refine ⟨g*t*g⁻¹,?_,?_⟩
  · unfold basisAction at *
    rw [← gauge_mul,inv_mul_cancel_right,gauge_mul,ht]
  · intro c hc
    have hcentr : g * scalarDiagonal D.dimension c = scalarDiagonal D.dimension c * g := by
      funext v
      apply Units.ext
      rw [Pi.mul_apply,Pi.mul_apply,Units.val_mul,Units.val_mul,scalar_val D,
        Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
    apply hn c
    suffices eq : g * t = g * scalarDiagonal D.dimension c from mul_left_cancel eq
    rw [hcentr,← hc,inv_mul_cancel_right]

theorem nonscalar (hz : Nonzero D) (g : BasisChanges D)
    (hn : ∀ c : ℂˣ, g ≠ scalarDiagonal D.dimension c) (c : ℂ) :
    (fun v => (g v).val : VertexSpace D) ≠ c • vertexIdentity D := by
  intro he
  have hv (v : D.V) : (g v).val = c • (1 : Matrix (Fin (D.dimension v)) _ ℂ) := congrFun he v
  have hc : c ≠ 0 := by
    obtain ⟨v,hv'⟩ := positive_vertex D hz
    let : Nonempty (Fin (D.dimension v)) := ⟨⟨0,hv'⟩⟩
    intro h
    apply det_unit_ne (g v)
    rw [hv,h,zero_smul,Matrix.det_zero]
  apply hn (Units.mk0 c hc)
  funext v
  apply Units.ext
  rw [scalar_val D]
  exact hv v

/-- The endomorphism below is the identity at the chosen stable tuple M.
Its kernel detects additional commuting endomorphisms at A. -/
def detector (D : Datum) (M : Ambient D) (F : ArrowCoords D →ₗ[ℂ] VertexSpace D)
    (A : Ambient D) : Module.End ℂ (VertexSpace D) :=
  1 + F.comp (matrixComplex D (A,A) - matrixComplex D (M,M))

theorem detector_zero (hz : Nonzero D) (M : Matrices D)
    (F : ArrowCoords D →ₗ[ℂ] VertexSpace D)
    (hF : ∀ v, matrixComplex D (M.val,M.val) (F (matrixComplex D (M.val,M.val) v)) =
      matrixComplex D (M.val,M.val) v)
    (A : Ambient D) (h : A ∈ bad D) : (detector D M.val F A).det = 0 := by
  obtain ⟨g,hg,hn⟩ := h
  let v : VertexSpace D := fun u => (g u).val
  let J := matrixComplex D (M.val,M.val)
  let K := matrixComplex D (A,A)
  have hv : K v = 0 := by
    have he := gauge_commutes D.source D.target D.dimension g A
    unfold basisAction at hg
    rw [hg] at he
    exact he
  obtain ⟨c,hc⟩ := kernel_scalar D hz M (v - F (J v)) (by
    change J (v - F (J v)) = 0
    rw [map_sub,show J (F (J v)) = J v from hF _,sub_self])
  have hk : K (vertexIdentity D) = 0 := by
    change KroneckerRingQuiverFamilies.commutation D.source D.target D.dimension A A (1 : VertexMap D.dimension ℂ) = 0
    funext a
    simp [KroneckerRingQuiverFamilies.commutation]
  have he : K (F (J v)) = 0 := by
    have ht := congrArg K hc
    rw [map_sub,hv,map_smul,hk,smul_zero,zero_sub,neg_eq_zero] at ht
    exact ht
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro hker
  have heq : F (J v) ∈ LinearMap.ker (detector D M.val F A) := by
    change F (J v) + F (K (F (J v)) - J (F (J v))) = 0
    rw [he,show J (F (J v)) = J v from hF _,zero_sub,map_neg,add_neg_cancel]
  rw [hker,Submodule.mem_bot] at heq
  rw [heq,sub_zero] at hc
  exact nonscalar hz g hn c hc

private theorem polynomial_linear (L : ArrowCoords D →ₗ[ℂ] ℂ) :
    ∃ p : King.Poly D, ∀ A : Ambient D, value (D := D) p A = L A := by
  classical
  let e (k : Entry D) : ArrowCoords D := fun a i j => if k = ⟨a,i,j⟩ then 1 else 0
  refine ⟨∑ k, MvPolynomial.X k * MvPolynomial.C (L (e k)),fun A => ?_⟩
  have ht : (∑ k, entries (D := D) A k • e k) = (show ArrowCoords D from A) := by
    funext a i j
    simp [Finset.sum_apply,e,entries]
  have he := congrArg L ht
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  simpa only [value,map_sum,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C] using he

theorem detector_polynomial (D : Datum) (M : Ambient D)
    (F : ArrowCoords D →ₗ[ℂ] VertexSpace D) :
    ∃ p : King.Poly D, ∀ A : Ambient D, value (D := D) p A = (detector D M F A).det := by
  classical
  let I := Fin (Module.finrank ℂ (VertexSpace D))
  let b := Module.finBasis ℂ (VertexSpace D)
  let T : ArrowCoords D →ₗ[ℂ] Module.End ℂ (VertexSpace D) :=
    { toFun := fun A => F.comp (matrixComplex D (A,A))
      map_add' := by
        intro A B
        apply LinearMap.ext
        intro f
        change F (matrixComplex D (A+B,A+B) f) = F (matrixComplex D (A,A) f) + F (matrixComplex D (B,B) f)
        rw [← map_add]
        exact congrArg F (commutation_add_pair D A A B B f)
      map_smul' := by
        intro c A
        apply LinearMap.ext
        intro f
        change F (matrixComplex D (c • A,c • A) f) = c • F (matrixComplex D (A,A) f)
        rw [← map_smul]
        exact congrArg F (commutation_scale_pair D A A f c) }
  let B := (LinearMap.toMatrix b b).toLinearMap.comp T
  have entry (i j : I) : ∃ p : King.Poly D, ∀ A : Ambient D, value (D := D) p A = B A i j :=
    polynomial_linear (D := D) { toFun := fun A => B A i j
                                 map_add' := by intros; rw [map_add]; rfl
                                 map_smul' := by intros; rw [map_smul]; rfl }
  choose p hp using entry
  let C := LinearMap.toMatrix b b (1 - T M)
  refine ⟨(Matrix.of fun i j : I => MvPolynomial.C (C i j) + p i j).det,fun A => ?_⟩
  have eq : detector D M F A = (1 - T M) + T A := by
    apply LinearMap.ext
    intro f
    change f + F (matrixComplex D (A,A) f - matrixComplex D (M,M) f) =
      f - F (matrixComplex D (M,M) f) + F (matrixComplex D (A,A) f)
    rw [map_sub]
    abel
  rw [eq,← LinearMap.det_toMatrix b,map_add]
  unfold value
  rw [RingHom.map_det]
  congr 1
  ext i j
  change MvPolynomial.eval _ (MvPolynomial.C (C i j) + p i j) = C i j + B A i j
  rw [map_add,MvPolynomial.eval_C]
  exact congrArg (C i j + ·) (hp i j A)

theorem detects_stable (hz : Nonzero D) (M : Matrices D) :
    ∃ p : King.Poly D, value (D := D) p M.val ≠ 0 ∧ ∀ A ∈ bad D, value (D := D) p A = 0 := by
  obtain ⟨F,hF⟩ := linear_splitting (matrixComplex D (M.val,M.val))
  obtain ⟨p,hp⟩ := detector_polynomial D M.val F
  refine ⟨p,?_,fun A h => (hp A).trans (detector_zero hz M F hF A h)⟩
  rw [hp]
  simp [detector]

end Reineke.Saturation

/-!
# Complex points of the stable open (Definition 7.75 and Lemma 7.76)

We compare the union of homogeneous stable charts with the prime predicate
of §2.1. The proof uses neither coprimality nor acyclicity.
-/
namespace Reineke.Saturation
open KroneckerPublishedModuli KroneckerRingQuiverFamilies Reineke.Coordinates
open KingWalterExperiment KingDimcaExperiment KroneckerKingCharacter
open KroneckerPublishedIndivisibility
open scoped Matrix ComplexConjugate
variable {D : Datum}

open AlgebraicGeometry AlgebraicGeometry.Scheme HomogeneousLocalization
open ProjPoints Relabel

theorem stable_off_bad (hb : Balanced D) {n : ℕ} (hn : 0 < n) (b : Form D n)
    (hz : Zeros D (bad D) b.poly) (A : Ambient D) (h : value (D := D) b.poly A ≠ 0) :
    stableAt D A := by
  refine ⟨hb,?_⟩
  intro U hu hp
  obtain ⟨W⟩ := subrep_hasMatrixWitness D.source D.target D.dimension A U
  refine lt_of_le_of_ne (King.nonpositive b hn A h W) ?_
  intro hw
  apply King.split_nonzero W hw b h
  apply hz
  refine ⟨_,King.fixes_split W,?_⟩
  intro c hc
  have eq := King.scalar_contraction W hu c hc
  change (∑ v, Module.finrank ℂ (U.space v)) < _ at hp
  rw [eq] at hp
  exact lt_irrefl _ hp

theorem chart_mem (x : Points D) :
    x.Mem (stableOpen D) ↔ ∃ t : StableChart D,
      t.sectionElt ∉ (King.support (forget x)).asHomogeneousIdeal := by
  rw [ComplexPoints.mem_iff (show King.Cpt from King.origin),stableOpen,
    TopologicalSpace.Opens.mem_iSup]
  rfl

/-- Complex points with comparable homogeneous primes in a common chart
coincide. Every element of the chart ring has the same complex value. -/
theorem chart_ext {n : ℕ} (g : King.Ring D) (hg : g ∈ King.grade D n) (hn : 0 < n)
    (x y : Points D) (hx : g ∉ (King.support (forget x)).asHomogeneousIdeal)
    (hy : g ∉ (King.support (forget y)).asHomogeneousIdeal)
    (h : ∀ i (r : King.Ring D), r ∈ King.grade D i →
      r ∈ (King.support (forget x)).asHomogeneousIdeal →
      r ∈ (King.support (forget y)).asHomogeneousIdeal) : x = y := by
  have hp : x ∈ Set.range (enter D g hg hn) := by rw [range_enter]; exact hx
  have hq : y ∈ Set.range (enter D g hg hn) := by rw [range_enter]; exact hy
  obtain ⟨p,rfl⟩ := hp
  obtain ⟨q,rfl⟩ := hq
  congr 1
  apply ComplexPoints.ext
  apply Spec.preimage_injective
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro u
  obtain ⟨a,rfl⟩ := HomogeneousLocalization.mk_surjective u
  let z := coord D g p (HomogeneousLocalization.mk a)
  have ht := (chart_test D g hg hn p (HomogeneousLocalization.mk a) {z}).mpr rfl
  apply Eq.symm
  apply (chart_test D g hg hn q (HomogeneousLocalization.mk a) {z}).mp
  rw [King.affine_mk] at ht ⊢
  obtain ⟨_,c,hc,he⟩ := ht
  refine ⟨hy,c,hc,h a.deg _ ?_ he⟩
  apply (King.grade D a.deg).sub_mem a.num.property
  have hs := SetLike.mul_mem_graded (King.scalar_mem D c) a.den.property
  rwa [zero_add] at hs

theorem from_chart (hz : Nonzero D) (hb : Balanced D) (x : Points D)
    (hx : x.Mem (stableOpen D)) : King.StablePrime (forget x) := by
  obtain ⟨t,ht⟩ := (chart_mem x).mp hx
  let P := King.support (forget x)
  let f := King.extract t.sectionElt t.degree
  have hf : King.homogeneous f ∉ P.asHomogeneousIdeal.toIdeal := by
    unfold f
    rw [King.recover t.homogeneous]
    exact ht
  obtain ⟨A,hA,ha⟩ := lift_chart P.isPrime f t.pos hf
  let M : Matrices D := ⟨A,t.criterion A ha⟩
  have hv := Expansion.visible hz hb M
  let y : Points D := ⟨King.morphism M hv,King.over_complex M hv⟩
  have hy : t.sectionElt ∉ (King.point M hv).asHomogeneousIdeal := by
    rw [King.vanishes M hv t.homogeneous,← King.recover t.homogeneous,King.eval_form]
    exact ha
  have eq : x = y := by
    apply chart_ext t.sectionElt t.homogeneous t.pos x y ht hy
    intro i r hr he
    change r ∈ (King.point M hv).asHomogeneousIdeal
    rw [King.vanishes M hv hr,← King.recover hr,King.eval_form]
    exact hA i (King.extract r i) (by rw [King.recover hr]; exact he)
  rw [eq]
  refine ⟨A,(Expansion.effective hz hb A).mp M.property,?_⟩
  intro i b
  change King.homogeneous b ∈ (King.point M hv).asHomogeneousIdeal ↔ readForm b M = 0
  rw [King.vanishes M hv (King.homogeneous_mem b),King.eval_form]

theorem to_chart (hz : Nonzero D) (hb : Balanced D) (x : Points D)
    (hx : King.StablePrime (forget x)) : x.Mem (stableOpen D) := by
  obtain ⟨A,hs,he⟩ := hx
  let M : Matrices D := ⟨A,(Expansion.effective hz hb A).mpr hs⟩
  let P := King.support (forget x)
  obtain ⟨d,hd,f,hf⟩ := hs.1
  have h : King.homogeneous f ∉ P.asHomogeneousIdeal.toIdeal := fun e => hf ((he d f).mp e)
  rcases separate_or_lift (Z := bad D) bad_invariant P.isPrime f hd h with
    ⟨B,hB,v,hfB⟩ | ⟨n,hn,b,hb',hbad⟩
  · have ho : ∃ g, basisAction D g M.val = B := by
      by_contra hn
      obtain ⟨r,_,h0,h1⟩ := Expansion.separates hz hb M B
        (King.numerical_semi hb ⟨d,hd,f,hfB⟩) hn
      exact h1 (v _ r.num ((he _ r.num).mpr h0))
    obtain ⟨g,rfl⟩ := ho
    obtain ⟨p,hp,hz'⟩ := detects_stable hz (Bundle.move D g M)
    exact False.elim (hp (hB p hz'))
  · apply (chart_mem x).mpr
    refine ⟨⟨n,hn,King.homogeneous b,King.homogeneous_mem b,?_⟩,hb'⟩
    intro B hB
    apply stable_off_bad hb hn b hbad B
    change value (D := D) ((Polynomial.monomial n b.poly).coeff n) B ≠ 0 at hB
    simpa only [Polynomial.coeff_monomial,Finsupp.single_eq_same] using hB

end Reineke.Saturation

namespace Reineke.Relabel
open KroneckerPublishedModuli

/-- Definition 7.75(3). For every complex point of the semi-invariant Proj,
membership in the union of stable charts is equivalent to King's stable
prime predicate. -/
theorem mem_stableOpen_iff {D : Datum} (hz : Nonzero D) (hb : Balanced D)
    (x : ProjPoints.Points D) :
    x.Mem (stableOpen D) ↔ King.StablePrime (ProjPoints.forget x) :=
  ⟨Saturation.from_chart hz hb x,Saturation.to_chart hz hb x⟩

end Reineke.Relabel

namespace KroneckerDeckModuliTransport
open Reineke KroneckerManuscriptQuiverDefinitions KroneckerManuscriptQuiverDefinitions.WordQuiver
open KroneckerManuscriptCoverClasses KroneckerManuscriptCoverStableCoordinates
open KroneckerManuscriptBipartiteStability KroneckerUniversalCoverStableIndex
open KroneckerManuscriptFiniteCoordinateStability
attribute [local instance] Classical.decEq Classical.propDecidable

/-- Lemma 7.76(1), on the support datum of a covering dimension vector. -/
theorem deck_mem_stableOpen_iff {Q : Quiver} (p : Q.Covering K3) (hp : p.IsUniversal)
    (a b : ℕ) (ha : 0 < a) (d : DimVecFin Q)
    (hd : d ∈ KroneckerManuscriptCoverClasses.CovDim p a b)
    (x : ProjPoints.Points (deckDatum p hp a b d)) :
    x.Mem (Relabel.stableOpen (deckDatum p hp a b d)) ↔ King.StablePrime (ProjPoints.forget x) := by
  obtain ⟨hz,_,hb⟩ := deck_hypotheses p hp a b ha d hd
  exact Relabel.mem_stableOpen_iff hz hb x

end KroneckerDeckModuliTransport
