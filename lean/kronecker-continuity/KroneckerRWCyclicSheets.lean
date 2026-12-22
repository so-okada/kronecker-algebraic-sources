import KroneckerRWWeightedCover

/-! The full integer cover of the complete bipartite quiver splits into m
copies of the integer cover of the Kronecker quiver. Sinks use Sum.inl. -/
noncomputable section
set_option autoImplicit false
namespace TorusLocalization
open KroneckerAbelianCover KroneckerTypedQuiverMaps
open KroneckerFullImageQuiverEmbedding Fin.CommRing

@[reducible] def kr (m : ℕ) : TypedQuiver :=
  ⟨Fin 2, Fin m, fun _ => 0, fun _ => 1⟩

abbrev Vertex (m : ℕ) := Fin m ⊕ Fin m

@[reducible] def bi (m : ℕ) : TypedQuiver :=
  ⟨Vertex m, Fin m × Fin m, fun e => .inr e.2, fun e => .inl e.1⟩

variable {m : ℕ} [NeZero m]

def color (c : Fin m) : ℤ := c.val
def diff (e : Fin m × Fin m) : ℤ := color (e.1 - e.2)

@[reducible] def K (m : ℕ) : TypedQuiver := cover (kr m) color
@[reducible] def B (m : ℕ) [NeZero m] : TypedQuiver := cover (bi m) diff

def side : Vertex m → Fin 2 := Sum.elim (fun _ => 1) (fun _ => 0)
def index : Vertex m → Fin m := Sum.elim id id

def residue (v : Vertex m × ℤ) : Fin m := index v.1 - (v.2 : Fin m)
def forgetV (v : Vertex m × ℤ) : Fin 2 × ℤ := (side v.1, v.2)
def forgetA (e : (Fin m × Fin m) × ℤ) : Fin m × ℤ := (e.1.1 - e.1.2, e.2)

def atSide (s : Fin 2) (j : Fin m) : Vertex m := if s = 0 then .inr j else .inl j

def liftV (r : Fin m) (v : Fin 2 × ℤ) : Vertex m × ℤ :=
  (atSide v.1 (r + (v.2 : Fin m)), v.2)

def liftA (r : Fin m) (e : Fin m × ℤ) : (Fin m × Fin m) × ℤ :=
  let j := r + (e.2 : Fin m)
  ((j + e.1, j), e.2)

omit [NeZero m] in
@[simp] theorem side_atSide (s : Fin 2) (j : Fin m) : side (atSide s j) = s := by
  fin_cases s <;> rfl

omit [NeZero m] in
@[simp] theorem index_atSide (s : Fin 2) (j : Fin m) : index (atSide s j) = j := by
  unfold atSide
  split <;> rfl

omit [NeZero m] in
@[simp] theorem atSide_index (u : Vertex m) : atSide (side u) (index u) = u := by
  cases u <;> rfl

@[simp] theorem cast_color (c : Fin m) : (color c : Fin m) = c := by
  simp [color]

@[simp] theorem forget_lift (r : Fin m) (v : Fin 2 × ℤ) : forgetV (liftV r v) = v := by
  simp [forgetV, liftV]

@[simp] theorem residue_lift (r : Fin m) (v : Fin 2 × ℤ) : residue (liftV r v) = r := by
  simp [residue, liftV]

@[simp] theorem lift_forget (v : Vertex m × ℤ) : liftV (residue v) (forgetV v) = v := by
  simp [liftV, residue, forgetV]

@[simp] theorem forget_lift_arrow (r : Fin m) (e : Fin m × ℤ) :
    forgetA (liftA r e) = e := by
  simp [forgetA, liftA]

theorem lift_forget_arrow (e : (B m).A) :
    liftA (residue ((B m).source e)) (forgetA e) = e := by
  rcases e with ⟨⟨i,j⟩,n⟩
  change ((j - (n : Fin m) + n + (i-j), j - (n : Fin m) + n),n) = ((i,j),n)
  simp

def sheet (r : Fin m) : QuiverMap (K m) (B m) where
  vertex := liftV r
  arrow := liftA r
  source _ := rfl
  target e := by
    rcases e with ⟨c,n⟩
    change ((Sum.inl (r + (n : Fin m) + c) : Vertex m), n + color (r + (n : Fin m) + c - (r + (n : Fin m)))) =
      (Sum.inl (r + ((n + color c : ℤ) : Fin m)), n + color c)
    rw [add_sub_cancel_left, Int.cast_add, cast_color, add_assoc]

theorem residue_arrow (e : (B m).A) :
    residue ((B m).source e) = residue ((B m).target e) := by
  rcases e with ⟨⟨i,j⟩,n⟩
  change j - (n : Fin m) = i - ((n + color (i-j) : ℤ) : Fin m)
  rw [Int.cast_add, cast_color]
  abel

theorem vertex_inj (r : Fin m) : Function.Injective (sheet r).vertex :=
  Function.LeftInverse.injective (g := forgetV) (forget_lift r)

theorem arrow_inj (r : Fin m) : Function.Injective (sheet r).arrow :=
  Function.LeftInverse.injective (g := forgetA) (forget_lift_arrow r)

theorem sheet_full (r : Fin m) : FullOnImage (sheet r) := by
  intro e u _ hs _
  have h : residue ((B m).source e) = r := (congrArg residue hs).trans (residue_lift r u)
  exact ⟨forgetA e, h ▸ lift_forget_arrow e⟩

/-- Both vertices and arrows are partitioned, including zero-dimensional vertices. -/
def vertexSheets (m : ℕ) [NeZero m] : Fin m × (K m).V ≃ (B m).V where
  toFun p := liftV p.1 p.2
  invFun v := (residue v, forgetV v)
  left_inv p := Prod.ext (residue_lift p.1 p.2) (forget_lift p.1 p.2)
  right_inv := lift_forget

def arrowSheets (m : ℕ) [NeZero m] : Fin m × (K m).A ≃ (B m).A where
  toFun p := liftA p.1 p.2
  invFun e := (residue ((B m).source e), forgetA e)
  left_inv p := by
    change (residue ((B m).source ((sheet p.1).arrow p.2)), forgetA (liftA p.1 p.2)) = p
    rw [(sheet p.1).source]
    exact Prod.ext (residue_lift _ _) (forget_lift_arrow _ _)
  right_inv := lift_forget_arrow

end TorusLocalization
