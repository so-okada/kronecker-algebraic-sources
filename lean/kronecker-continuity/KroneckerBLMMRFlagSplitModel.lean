import KroneckerBLMMRFlagInduced

/-!
# Coordinates adapted to an invariant pair

The first summand models the quotient and the second the subobject.
In these coordinates the non-diagonal block maps the source of the
quotient into the sink of the subobject.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags

structure Adapted (R S T : Finset Label) (U : Spaces R) where
  e : ∀ t, Fibre R t ≃ₗ[ℂ] (Fibre S t × Fibre T t)
  sub : ∀ t x, x ∈ U t ↔ (e t x).1 = 0
  step : ∀ t k x, x ∈ stepSpace R t k ↔
    (e t x).1 ∈ stepSpace S t k ∧ (e t x).2 ∈ stepSpace T t k

variable {m : ℕ} {R S T : Finset Label} {U : Spaces R}

def offMap (u : Blocks m S T) (j : Fin m) : Fibre S true →ₗ[ℂ] Fibre T false :=
  let M : Matrix ↥(part false T) ↥(part true S) ℂ := fun v i => u j i v
  Matrix.toLin' M

theorem offMap_apply (u : Blocks m S T) (j : Fin m) (x : Fibre S true)
    (v : ↥(part false T)) :
    offMap u j x v = ∑ i : ↥(part true S), u j i v * x i := rfl

namespace Adapted
variable (d : Adapted R S T U)

def lower (V : Spaces T) : Spaces R :=
  fun t => ((⊥ : Submodule ℂ (Fibre S t)).prod (V t)).comap (d.e t).toLinearMap

def upper (V : Spaces S) : Spaces R :=
  fun t => ((V t).prod (⊤ : Submodule ℂ (Fibre T t))).comap (d.e t).toLinearMap

theorem mem_lower (V : Spaces T) (t : Bool) (x : Fibre R t) :
    x ∈ d.lower V t ↔ (d.e t x).1 = 0 ∧ (d.e t x).2 ∈ V t := Iff.rfl

theorem mem_upper (V : Spaces S) (t : Bool) (x : Fibre R t) :
    x ∈ d.upper V t ↔ (d.e t x).1 ∈ V t :=
  ⟨fun h => h.1, fun h => ⟨h, Submodule.mem_top⟩⟩

def Triangular (A : Blocks m R R) (B : Blocks m S S) (C : Blocks m T T)
    (u : Blocks m S T) : Prop :=
  ∀ j x, d.e false (arrowMap A j x) =
    (arrowMap B j (d.e true x).1,
      offMap u j (d.e true x).1 + arrowMap C j (d.e true x).2)

end Adapted
end BLMMRPrimitive.Flags
end
