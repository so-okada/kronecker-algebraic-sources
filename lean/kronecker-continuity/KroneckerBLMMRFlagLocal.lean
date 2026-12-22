import KroneckerBLMMRFlagChambers
import KroneckerBLMMRFlagGeneric
import KroneckerBLMMRFlagLabels
import KroneckerBLMMRFlagBridge

/-!
# From local Euler calculations to finite enumeration

The input concerns one chamber or one wall at a time, together with the
two extreme values. The choice of rational weights, the order of all
factors, and the determinant cut are constructed here.
-/

set_option autoImplicit false
noncomputable section
namespace BLMMRPrimitive.Flags
open Recurrence KroneckerScopedModuli KroneckerAllMPublishedDatum
open KroneckerFiniteCoefficientIntegration

structure LocalValues (m a b : ℕ) (E : ℤ) (L : Finset Label) (w : Label → ℚ) where
  X : ℚ → Vec Label
  law : ChamberLaw m L w X
  first : ∃ B : ℚ, ∀ x < B, ∀ R ⊆ L, R.Nonempty →
    X x R = if R.card = 1 then 1 else 0
  last : ∃ B : ℚ, ∀ y : ℚ, B < y →
    X y L = (a.factorial : ℤ) * (b.factorial : ℤ) * E

def LocalGeometry (G : Geometry) : Prop :=
  ∀ m a b : ℕ, 3 ≤ m → 0 < a → 0 < b → a.Coprime b →
    ∀ L : Finset Label, size false L = a → size true L = b →
    ∀ w : Label → ℚ, Decreasing L w → Generic L w →
    Nonempty (LocalValues m a b (G.euler (datum m b a)) L w)

theorem extremes (W : Finset ℚ) (A B : ℚ) :
    ∃ x y : ℚ, x < A ∧ B < y ∧ x < y ∧ (∀ c ∈ W, x < c) ∧ (∀ c ∈ W, c < y) := by
  let F := insert A (insert B W)
  have hf : F.Nonempty := ⟨A, by simp [F]⟩
  let x := F.min' hf - 1
  let y := F.max' hf + 1
  have bounds (c : ℚ) (hc : c ∈ F) : x < c ∧ c < y := by
    dsimp only [x, y]
    constructor <;> linarith [Finset.min'_le F c hc, Finset.le_max' F c hc]
  have ha := bounds A (by simp [F])
  have hb := bounds B (by simp [F])
  exact ⟨x, y, ha.1, hb.2, ha.1.trans ha.2,
    fun c hc => (bounds c (by simp [F, hc])).1, fun c hc => (bounds c (by simp [F, hc])).2⟩

theorem wall_data_of_values {m a b r s : ℕ} {E : ℤ} {L : Finset Label}
    {l k : List Label} {w : Label → ℚ}
    (ha : 0 < a) (hr : a < r) (hd : delta r s a b = 1)
    (h₁ : size false L = a) (h₂ : size true L = b)
    (hl : Arm false L l) (hk : Arm true L k) (hw : Decreasing L w) (hgen : Generic L w)
    (V : LocalValues m a b E L w) : Nonempty (WallData m a b r s E) := by
  obtain ⟨A, hA⟩ := V.first
  obtain ⟨B, hB⟩ := V.last
  obtain ⟨x,y,hxA,hyB,hxy,hx,hy⟩ := extremes (times L w) A B
  have hx' : x ∉ times L w := fun h => (lt_irrefl x) (hx x h)
  have hy' : y ∉ times L w := fun h => (lt_irrefl y) (hy y h)
  obtain ⟨u,hu⟩ := chamber_exists hgen hx'
  obtain ⟨v,hv⟩ := chamber_exists hgen hy'
  obtain ⟨hsn,hsm⟩ := singleton_list hl hk
  let D := kronecker m r s
  have start := sweep_start D (V.X x) (slope w x) L u ((singles l).reverse ++ singles k)
    hu.nodup (fun R => (hu.mem R).trans mem_family) hu.order hsn hsm
    (singleton_order hl hk hw hx hgen) (hA x hxA)
  have middle := chamber_sweep r s hgen V.law hxy hx' hy' hu hv
  let P := fun R : Finset Label => decide (0 < D.degree R)
  have neg (S : Finset Label) (hs : S ∈ v) (hp : P S = false) : D.degree S < 0 := by
    obtain ⟨hsub, hne⟩ := mem_family.mp ((hv.mem S).mp hs)
    refine lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false hp)) ?_
    change (kronecker m r s).degree S ≠ 0
    rw [label_degree]
    exact no_tie ha hr hd ((size_mono false hsub).trans h₁.le) (size_nonzero hne.ne_empty)
  have finish := ordered_split D (V.X y) P hv.nodup hv.order
    (fun S hS T hT hp hn hd' => positive_before_negative
      ((hv.mem S).mp hS) ((hv.mem T).mp hT) hd'
      (show 0 < (kronecker m r s).degree S from of_decide_eq_true hp) (neg T hT hn) hy hgen)
  have hdeg : D.degree L = 1 := by
    change (kronecker m r s).degree L = 1
    rw [label_degree, h₁, h₂]
    exact hd
  have hL : L.Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro he
    simp [he, Form.degree] at hdeg
  refine ⟨{
    L := L, sinks := l, sources := k, ha := h₁, hb := h₂, sinkArm := hl, sourceArm := hk
    pos := v.filter P, neg := v.filter (fun R => !(P R)), chi := V.X y
    positive := fun S hs => of_decide_eq_true (List.mem_filter.mp hs).2
    negative := ?_, nodup := hv.nodup.filter _, full := ?_
    sweep := (start.trans middle).trans finish, flags := hB y hyB }⟩
  · intro S hs
    obtain ⟨hs',hn⟩ := List.mem_filter.mp hs
    exact neg S hs' (by simpa using hn)
  · exact List.mem_filter.mpr ⟨(hv.mem L).mpr (mem_family.mpr ⟨fun _ h => h,hL⟩),
      by simp [P,hdeg]⟩

theorem flag_geometry_of_local (G : Geometry) (hg : LocalGeometry G) :
    FlagGeometry G := by
  intro m a b r s hm ha hb hc hr _ hd
  obtain ⟨L,l,k,h₁,h₂,hl,hk⟩ := arms_exist a b
  obtain ⟨w,hw,hgen⟩ := generic_exists L
  obtain ⟨V⟩ := hg m a b hm ha hb hc L h₁ h₂ w hw hgen
  exact wall_data_of_values ha hr hd h₁ h₂ hl hk hw hgen V

theorem finite_enumeration_of_local (G : Geometry) (h : LocalGeometry G) :
    Nonempty (FiniteEnumeration G) :=
  finite_enumeration_of_flags G (flag_geometry_of_local G h)

end BLMMRPrimitive.Flags
end
