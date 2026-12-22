import KroneckerBLMMRFlagCentral
import KroneckerBLMMRFlagOrbitOpen

/-!
# Partial coordinate flags at the central stable locus

The cut on each arm records the first integer whose step is not
prescribed. The zero cut imposes no condition on changes of bases.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

abbrev Cut := Bool → ℕ
abbrev Gauge (R : Finset Label) := ∀ t, Fibre R t ≃ₗ[ℂ] Fibre R t
abbrev Rep (m : ℕ) (R : Finset Label) := {A : Blocks m R R // CentralStable A}

variable {m : ℕ} {R : Finset Label}

def Keeps (K : Cut) (g : Gauge R) : Prop :=
  ∀ t k, k < K t → ∀ x, g t x ∈ stepSpace R t k ↔ x ∈ stepSpace R t k

def Inter (g : Gauge R) (A B : Blocks m R R) : Prop :=
  ∀ j x, g false (arrowMap A j x) = arrowMap B j (g true x)

def Related (K : Cut) (A B : Rep m R) : Prop :=
  ∃ g : Gauge R, Keeps K g ∧ Inter g A.val B.val

def tail (R : Finset Label) (K : Cut) (t : Bool) : Finset ↥(part t R) :=
  Finset.univ.filter fun i => K t ≤ i.val.2

def advance (K : Cut) (t : Bool) (k : ℕ) : Cut := Function.update K t (k+1)

end BLMMRPrimitive.Flags.Tower
end
