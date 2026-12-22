import KroneckerBLMMRFlagLift
import KroneckerBLMMRPrimitive

/-!
# Conditional assembly of the complete-flag argument

A finite sweep starts with the two products of singleton factors. The only
Euler number in WallData occurs in the final complete-flag fibre formula.
Neither the recurrence nor a weighted count occurs in the premises.
-/

set_option autoImplicit false
noncomputable section
namespace BLMMRPrimitive.Flags
open Recurrence KroneckerScopedModuli KroneckerAllMPublishedDatum
open KroneckerFiniteCoefficientIntegration

/-- The two endpoints of a sequence of local wall moves, with the
geometric normalization at the full set. The sink list is given in the
order for the inverse, hence reversed in the initial product. -/
structure WallData (m a b r s : ℕ) (E : ℤ) where
  L : Finset Label
  sinks : List Label
  sources : List Label
  ha : size false L = a
  hb : size true L = b
  sinkArm : Arm false L sinks
  sourceArm : Arm true L sources
  pos : List (Finset Label)
  neg : List (Finset Label)
  chi : Vec Label
  positive : ∀ S ∈ pos, 0 < (kronecker m r s).degree S
  negative : ∀ S ∈ neg, (kronecker m r s).degree S < 0
  nodup : pos.Nodup
  full : L ∈ pos
  sweep : (kronecker m r s).Sweep (fun _ => 1)
    ((singles sinks).reverse ++ singles sources) chi (pos ++ neg)
  flags : chi L = (a.factorial : ℤ) * (b.factorial : ℤ) * E

variable {m a b r s : ℕ} {E : ℤ}

/-- The two products at the end of the sweep satisfy Equation (13). -/
theorem WallData.balanced (W : WallData m a b r s E) :
    (kronecker m r s).BalancedPair W.L (singles W.sinks) (singles W.sources)
      (fun _ => -1) (fun _ => 1)
      ((kronecker m r s).product W.chi W.pos Form.unitVector)
      ((kronecker m r s).product (fun S => -W.chi S) W.neg.reverse Form.unitVector) := by
  let D := kronecker m r s
  refine ⟨⟨D.product_origin _ _, D.product_origin _ _⟩, ?_, ?_, ?_⟩
  · intro R _ hn hr
    exact D.product_support 1 W.chi W.pos (by simpa [D] using W.positive) R hn
      (by simpa [D] using hr)
  · intro R _ hn hr
    refine D.product_support (-1) (fun S => -W.chi S) W.neg.reverse ?_ R hn ?_
    · intro S hs
      simpa [D] using W.negative S (List.mem_reverse.mp hs)
    · simpa [D] using hr
  · intro R _
    have hneg : ∀ S ∈ W.neg, S.Nonempty := by
      intro S hs
      apply Finset.ne_empty_iff_nonempty.mp
      intro he
      have hlt := W.negative S hs
      simp [he, Form.degree] at hlt
    have hsing : ∀ S ∈ (singles W.sinks).reverse, S.Nonempty := by
      intro S hs
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
      exact Finset.singleton_nonempty i
    let v := D.product (fun S => -W.chi S) W.neg.reverse Form.unitVector
    have he := W.sweep.product_eq v
    rw [D.product_append, D.product_append] at he
    have cancel : D.product W.chi W.neg v = Form.unitVector :=
      D.product_inverse_right W.chi W.neg hneg Form.unitVector
    rw [cancel] at he
    have inv := D.product_inverse (fun _ => 1) (singles W.sinks).reverse hsing
      (D.product (fun _ => 1) (singles W.sources) v)
    rw [List.reverse_reverse] at inv
    exact congrFun ((congrArg (D.product (fun _ => -1) (singles W.sinks)) he.symm).trans inv) R

/-- At determinant one, uniqueness on labelled subsets identifies
the full coefficient. The two factorials cancel over the integers. -/
theorem computed_of_wall_data (ha : 0 < a) (hr : a < r) (hs : b < s)
    (hd : delta r s a b = 1) (W : WallData m a b r s E) :
    computed m a b r s = (m : ℤ) * E := by
  have spec := solve_spec a b r s (binLeft m s) (binRight m r)
    (fun _ _ hp _ hn => no_tie ha hr hd hp hn)
  have hpair := lift_balanced W.ha W.hb hr.le hs.le W.sinkArm W.sourceArm spec
  have he := ((kronecker m r s).balanced_unique hpair W.balanced W.L
    (fun _ hi => hi)).1
  have deg : (kronecker m r s).degree W.L = 1 := by
    rw [label_degree, W.ha, W.hb]
    exact hd
  rw [(kronecker m r s).product_primitive W.chi W.pos W.positive W.nodup W.L deg,
    ite_eq_left W.full, W.flags, liftArray, W.ha, W.hb] at he
  have hf : (a.factorial : ℤ) * (b.factorial : ℤ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero a)
      (by exact_mod_cast Nat.factorial_ne_zero b)
  apply mul_left_cancel₀ hf
  calc
    _ = (m : ℤ) * ((a.factorial : ℤ) * (b.factorial : ℤ) * E) := he
    _ = _ := by ring

/-- Explicit geometric input. Constructing the sweep from flag moduli
and identifying the final fibre Euler number are separate obligations. -/
def FlagGeometry (G : Geometry) : Prop :=
  ∀ m a b r s : ℕ, 3 ≤ m → 0 < a → 0 < b → a.Coprime b →
    a < r → b < s → delta r s a b = 1 →
    Nonempty (WallData m a b r s (G.euler (datum m b a)))

theorem euler_comparison_of_flags (G : Geometry) (h : FlagGeometry G) :
    EulerComparison G := by
  intro m a b r s hm ha hb hc hr hs hd
  obtain ⟨W⟩ := h m a b r s hm ha hb hc hr hs hd
  exact computed_of_wall_data ha hr hs hd W

theorem finite_enumeration_of_flags (G : Geometry) (h : FlagGeometry G) :
    Nonempty (FiniteEnumeration G) :=
  finite_enumeration_of_comparison G (euler_comparison_of_flags G h)

end BLMMRPrimitive.Flags
end
