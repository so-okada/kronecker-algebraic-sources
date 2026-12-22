import KroneckerWeistApplicationGates
import KroneckerStableSupportTypedConnectivity
import Mathlib.Data.ZMod.Defs

/-! Integral arrow weights and finite support. Degree translation acts on the
whole cover, including unoccupied vertices. -/
noncomputable section
set_option autoImplicit false
namespace TorusLocalization
open KroneckerAbelianCover KroneckerTypedQuiverMaps
open KroneckerFiniteSupportInducedQuiver KroneckerFullImageQuiverEmbedding
attribute [local instance] Classical.decEq Classical.propDecidable

@[reducible] def cover (Q : TypedQuiver) (w : Q.A → ℤ) : TypedQuiver where
  V := Q.V × ℤ
  A := Q.A × ℤ
  source e := (Q.source e.1, e.2)
  target e := (Q.target e.1, e.2 + w e.1)

variable {Q : TypedQuiver} (w : Q.A → ℤ)

def arrowCode (d : (cover Q w).V →₀ ℕ)
    (e : (supportQuiver (cover Q w) d).A) : Q.A × SupportVertex d :=
  (e.val.1, ⟨(cover Q w).source e.val, e.property.1⟩)

theorem code_injective (d : (cover Q w).V →₀ ℕ) :
    Function.Injective (arrowCode w d) := by
  intro e f h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun z => z.1) h
  · exact congrArg (fun z => z.2.val.2) h

@[instance_reducible] def finiteArrows [Fintype Q.A] (d : (cover Q w).V →₀ ℕ) :
    Fintype (supportQuiver (cover Q w) d).A :=
  Fintype.ofInjective (arrowCode w d) (code_injective w d)

def shift {V : Type} (c : ℤ) (v : V × ℤ) : V × ℤ := (v.1, v.2 + c)

theorem shift_inj {V : Type} (c : ℤ) : Function.Injective (shift (V := V) c) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  simpa [shift] using h

def translation (c : ℤ) : QuiverMap (cover Q w) (cover Q w) where
  vertex := shift c
  arrow := shift c
  source _ := rfl
  target e := Prod.ext rfl (add_right_comm e.2 c (w e.1))

theorem translation_full (c : ℤ) : FullOnImage (translation w c) := by
  intro e _ _ _ _
  exact ⟨(e.1,e.2-c),Prod.ext rfl (sub_add_cancel _ _)⟩

variable {V W : Type}

/-- A nonempty support with minimum degree zero. -/
def Normal (d : V × ℤ →₀ ℕ) : Prop :=
  (∃ v ∈ d.support, v.2 = 0) ∧ ∀ v ∈ d.support, 0 ≤ v.2

theorem normal_push_iff (d : V × ℤ →₀ ℕ) (f : V × ℤ → W × ℤ)
    (hi : Function.Injective f) (hf : ∀ v, (f v).2 = v.2) :
    Normal (d.mapDomain f) ↔ Normal d := by
  have h : (d.mapDomain f).support = d.support.image f :=
    Finsupp.mapDomain_support_of_injective hi d
  simp only [Normal, h, Finset.exists_mem_image, Finset.forall_mem_image, hf]

theorem normalize (d : V × ℤ →₀ ℕ) (hd : d ≠ 0) :
    ∃! c : ℤ, Normal (d.mapDomain (shift c)) := by
  obtain ⟨v,hv,hle⟩ := Finset.exists_min_image d.support Prod.snd
    (Finsupp.support_nonempty_iff.mpr hd)
  have hs (c : ℤ) : (d.mapDomain (shift c)).support = d.support.image (shift c) :=
    Finsupp.mapDomain_support_of_injective (shift_inj c) d
  refine ⟨-v.2, ?_, ?_⟩
  · change Normal (d.mapDomain (shift (-v.2)))
    rw [Normal, hs]
    refine ⟨⟨_, Finset.mem_image_of_mem (shift (-v.2)) hv, add_neg_cancel _⟩, ?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have h := hle x hx
    change 0 ≤ x.2 + -v.2
    omega
  · intro c hc
    rw [Normal, hs] at hc
    obtain ⟨⟨y,hy,he⟩,hp⟩ := hc
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have h := hp _ (Finset.mem_image_of_mem (shift c) hv)
    have k := hle x hx
    change x.2 + c = 0 at he
    change 0 ≤ v.2 + c at h
    omega

end TorusLocalization
