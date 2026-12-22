import KroneckerRWGradedModuli

/-! Lifts of an occupied word support to a finite quiver over the base.
The intermediate grading index includes dimensions with empty stable locus. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WeistLocalization
open KroneckerPublishedModuli KroneckerAbelianCover TorusLocalization
attribute [local instance] Classical.decEq Classical.propDecidable

abbrev quiv (D : Datum) : TypedQuiver := ⟨D.V,D.A,D.source,D.target⟩

abbrev dim (D : Datum) : D.V →₀ ℕ := Finsupp.equivFunOnFinite.symm D.dimension

abbrev Grade (D : Datum) (w : D.A → ℤ) :=
  {d : (cover (quiv D) w).V →₀ ℕ // Normal d ∧ ∀ v, d.mapDomain Prod.fst v = D.dimension v}

abbrev child (D : Datum) (w : D.A → ℤ) (i : Grade D w) : Datum :=
  @gradedDatum (quiv D) D.arrows w D.weight i.val

def Active (B : Datum) :=
  {q : Class B // Compatible B q.out ∧ Nonempty (canonical (coverDatum B q.out))}

abbrev top {B : Datum} (q : Active B) : Datum := coverDatum B q.val.out

def value {B : Datum} (q : Active B) : ℤ := chi (coverDatum B q.val.out)

structure Painting (B D : Datum) where
  side : D.V → B.V
  color : D.A → B.A

variable {B D : Datum}

structure Painting.Valid (P : Painting B D) : Prop where
  source : ∀ e, B.source (P.color e) = P.side (D.source e)
  target : ∀ e, B.target (P.color e) = P.side (D.target e)
  hs : Function.Injective (fun e => (D.source e, P.color e))
  ht : Function.Injective (fun e => (D.target e, P.color e))
  weight : ∀ x, D.weight x = B.weight (P.side x)
  push : (dim D).mapDomain P.side = dim B

def Painting.up (P : Painting B D) (w : D.A → ℤ) (i : Grade D w) :
    Painting B (child D w i) where
  side x := P.side x.val.1
  color e := P.color e.val.1

structure Lift (P : Painting B D) (q : Active B) where
  v : (top q).V → D.V
  a : (top q).A → D.A
  side : ∀ x, P.side (v x) = x.val.1
  color : ∀ e, P.color (a e) = e.val.1
  source : ∀ e, D.source (a e) = v ((top q).source e)
  target : ∀ e, D.target (a e) = v ((top q).target e)
  push : (dim (top q)).mapDomain v = dim D

@[ext] theorem Lift.ext {P : Painting B D} {q : Active B} {f g : Lift P q}
    (hv : f.v = g.v) (ha : f.a = g.a) : f = g := by
  cases f
  cases g
  congr

end WeistLocalization
