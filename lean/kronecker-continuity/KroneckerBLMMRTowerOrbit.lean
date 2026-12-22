import KroneckerBLMMRTowerModel

/-!
# Forgetting part of a coordinate flag

All the quotients in the tower use the same open set of centrally
stable matrices. The relation changes as the cuts move.
-/

noncomputable section
set_option autoImplicit false
namespace BLMMRPrimitive.Flags.Tower

variable {m : ℕ} {R : Finset Label} {K H : Cut} {g f : Gauge R}
  {A B C : Blocks m R R}

def inv (g : Gauge R) : Gauge R := fun t => (g t).symm
def comp (f g : Gauge R) : Gauge R := fun t => (g t).trans (f t)

theorem Keeps.inv (h : Keeps K g) : Keeps K (Tower.inv g) := by
  intro t k hk x
  simpa only [Tower.inv,LinearEquiv.apply_symm_apply] using
    (h t k hk ((g t).symm x)).symm

theorem Keeps.comp (hf : Keeps K f) (hg : Keeps K g) : Keeps K (Tower.comp f g) :=
  fun t k hk x => (hf t k hk (g t x)).trans (hg t k hk x)

theorem Keeps.mono (hg : Keeps H g) (hle : K ≤ H) : Keeps K g :=
  fun t k hk => hg t k (hk.trans_le (hle t))

theorem Inter.inv (h : Inter g A B) : Inter (Tower.inv g) B A := by
  intro j x
  apply (g false).injective
  simp only [Tower.inv,LinearEquiv.apply_symm_apply,h j]

theorem Inter.comp (hf : Inter f B C) (hg : Inter g A B) : Inter (Tower.comp f g) A C := by
  intro j x
  change f false (g false _) = arrowMap C j (f true (g true x))
  rw [hg j x,hf j]

def rel (m : ℕ) (R : Finset Label) (K : Cut) : Setoid (Rep m R) where
  r := Related K
  iseqv := by
    constructor
    · intro a
      exact ⟨fun _ => LinearEquiv.refl ℂ _,fun _ _ _ _ => Iff.rfl,fun _ _ => rfl⟩
    · rintro a b ⟨g,hg,h⟩
      exact ⟨inv g,hg.inv,h.inv⟩
    · rintro a b c ⟨g,hg,h⟩ ⟨f,hf,h'⟩
      exact ⟨comp f g,hf.comp hg,h'.comp h⟩

def Partial (m : ℕ) (R : Finset Label) (K : Cut) : TopCat.{0} :=
  TopCat.of (Quotient (rel m R K))

def proj (m : ℕ) (R : Finset Label) (K : Cut) : Rep m R → Partial m R K :=
  Quotient.mk (rel m R K)

theorem proj_eq (a b : Rep m R) : proj m R K a = proj m R K b ↔ Related K a b :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

theorem proj_surjective (m : ℕ) (R : Finset Label) (K : Cut) :
    Function.Surjective (proj m R K) := Quotient.mk_surjective

theorem continuous_proj (m : ℕ) (R : Finset Label) (K : Cut) :
    Continuous (proj m R K) := continuous_quotient_mk'

def Lifts (m : ℕ) (R : Finset Label) (K : Cut) : Prop :=
  ∀ x : Partial m R K, ∃ U : Set (Partial m R K), IsOpen U ∧ x ∈ U ∧
    ∃ a : U → Rep m R, Continuous a ∧ ∀ y, proj m R K (a y) = y.val

def forget (m : ℕ) (R : Finset Label) (hle : K ≤ H) : Partial m R H → Partial m R K := by
  change Quotient (rel m R H) → _
  refine Quotient.lift (proj m R K) ?_
  rintro a b ⟨g,hg,h⟩
  exact (proj_eq a b).mpr ⟨g,hg.mono hle,h⟩

theorem forget_proj (hle : K ≤ H) (a : Rep m R) :
    forget m R hle (proj m R H a) = proj m R K a := rfl

theorem continuous_forget (m : ℕ) (R : Finset Label) (hle : K ≤ H) :
    Continuous (forget m R hle) := by
  unfold forget
  apply Continuous.quotient_lift
  exact continuous_proj m R K

end BLMMRPrimitive.Flags.Tower
end
